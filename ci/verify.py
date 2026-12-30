"""Standalone Lean gate with exact compiled and Python certificate replay."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
ROOT = Path.cwd()
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
EXPORT_MODULE = 'SunflowerC665Contract'
EXPORT_FILE = 'ci/lean_witnesses.json'
CERTIFICATE = 'cert_c_pure_decimal.json'


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.'):
        if directory == '.' and '.git' in dirs:
            dirs.remove('.git')
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        files.update(str(Path(directory, name)) for name in names)
    listed = set()
    for line in Path('SHA256SUMS.txt').read_text().splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    require({WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain'} <= listed, 'gate files missing')
    subprocess.run(['shasum', '-a', '256', '-c', 'SHA256SUMS.txt'], check=True)
    return listed


# Inspect compiled declarations directly. No name extraction from source
# and no matching pretty-printed messages on stdout.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    match (← getConstInfo name) with
    | .axiomInfo _ => throwError "custom axiom {name}"
    | .thmInfo _ =>
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {name}"
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
    | _ => pure ()
  IO.FS.writeFile "observed.json" (Json.arr rows).compress
"""


def compile_proofs(proofs, temp):
    require(any(proofs.values()), 'empty theorem contract')
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    lean = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
    for path, expected in proofs.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*(/[a-zA-Z][a-zA-Z0-9_]*)*\.lean', path),
                f'unsupported module path {path}')
        require(isinstance(expected, dict), f'expected theorem map in {path}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        module = path[:-5].replace('/', '.')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        subprocess.run([*lean, '-o', path[:-5] + '.olean', path],
                       cwd=build, env=env, check=True, timeout=1200)
        probe = temp / 'BackfillAudit.lean'
        code = PROBE.replace('MODULE', module)
        if module == EXPORT_MODULE:
            code += '  IO.FS.writeFile "witnesses.json" SunflowerC665Contract.witnessText\n'
        probe.write_text(code)
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
        if module == EXPORT_MODULE:
            data = (temp / 'witnesses.json').read_bytes()
            require(data and data == Path(EXPORT_FILE).read_bytes(), 'compiled witnesses differ')
            print('Lean witness export matched', hashlib.sha256(data).hexdigest(), flush=True)
        observed = unique(json.loads(result.read_text()))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)


def smoke(tests, proofs, sources, temp):
    require(isinstance(tests, list), 'smoke must be an array')
    programs = {}
    for index, test in enumerate(tests):
        require({'source', 'args', 'stderr'} <= test.keys() and
                test.keys() <= {'source', 'args', 'stdout', 'stderr', 'embedded', 'stdout_file'}
                and len(test.keys() & {'stdout', 'stdout_file', 'embedded'}) == 1,
                f'bad smoke entry {index}')
        src, args = test['source'], test['args']
        require(src in sources and isinstance(args, list) and all(isinstance(x, str) for x in args),
                f'bad invocation {index}')
        if src not in programs:
            if src.endswith('.cpp'):
                binary = temp / f'companion{index}'
                subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                                '-Werror', str(ROOT / src), '-o', str(binary)],
                               check=True, timeout=240)
                programs[src] = [str(binary)]
            else:
                programs[src] = [sys.executable, '-I', '-B', src]
        run = subprocess.run([*programs[src], *args], capture_output=True,
                             timeout=300, stdin=subprocess.DEVNULL)
        print(src, args, 'exit', run.returncode, 'stdout bytes', len(run.stdout),
              'stderr bytes', len(run.stderr), flush=True)
        require(run.returncode == 0, (run.stdout + run.stderr)[-2000:])
        for stream in ['stdout', 'stderr']:
            data = getattr(run, stream).decode('utf-8')
            if stream == 'stdout' and 'stdout_file' in test:
                require(test['stdout_file'] == CERTIFICATE and
                        run.stdout == Path(CERTIFICATE).read_bytes(), 'fresh certificate differs')
                print('Decimal certificate matched', hashlib.sha256(run.stdout).hexdigest(), flush=True)
            elif stream == 'stdout' and 'embedded' in test:
                require('stdout' not in test, 'ambiguous stdout rule')
                file, start, end = test['embedded']
                require(file in proofs and start and end and start != end, 'invalid embedded region')
                text = Path(file).read_bytes().decode('utf-8')
                require(text.count(start) == text.count(end) == 1, 'nonunique region')
                left, right = text.index(start), text.index(end)
                require(left < right and data == text[left:right+len(end)], 'certificate differs')
            else:
                pattern = test[stream]
                require(isinstance(pattern, str) and re.fullmatch(pattern, data),
                        f'{src} unexpected {stream} {data[:1000]!r}')
            if stream == 'stdout':
                require(data.strip(), 'empty smoke output')
            if data and len(data) < 3000:
                print(data, end='')
    require(set(programs) == sources, f'untested companions {sources - set(programs)}')


def main():
    require(__debug__ and len(sys.argv) == 1, 'run python3 -I -B ci/verify.py')
    manifest = Path('SHA256SUMS.txt').read_bytes()
    files = integrity()
    require(Path('lean-toolchain').read_text().strip() == PIN, 'wrong Lean pin')
    version = subprocess.check_output(['lean', '--version'], text=True,
                                      env=dict(os.environ, ELAN_TOOLCHAIN=PIN))
    require(version.startswith('Lean (version 4.37.1,'), f'unexpected Lean version {version}')
    print(version, end='', flush=True)
    contract = json.loads(Path(CONTRACT).read_text(), object_pairs_hook=unique)
    require(contract.keys() == {'proofs', 'smoke', 'reviewed_sha256'}, 'invalid contract keys')
    proofs = contract['proofs']
    require(isinstance(proofs, dict) and set(proofs) == {f for f in files if f.endswith('.lean')},
            'proofs must enumerate every Lean source exactly once')
    sources = {f for f in files if f.endswith(('.py', '.cpp'))} - {'ci/verify.py'}
    # The mutable manifest alone cannot pin a definition behind a theorem type.
    reviewed = contract['reviewed_sha256']
    require(reviewed.keys() == set(proofs) | sources | {CERTIFICATE, EXPORT_FILE}
            and EXPORT_MODULE + '.lean' in proofs, 'incomplete review inventory')
    for path, digest in reviewed.items():
        require(hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest,
                f'{path} differs from the reviewed contract')
    require(any(t.get('stdout_file') == CERTIFICATE and t['source'] == 'certify_c_pure_decimal.py'
                and t['args'] == [] for t in contract['smoke']), 'no default certificate replay')
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        compile_proofs(proofs, temp)
        smoke(contract['smoke'], proofs, sources, temp)
    require(manifest == Path('SHA256SUMS.txt').read_bytes(), 'manifest changed')
    require(integrity() == files, 'checkout file list changed')


if __name__ == '__main__':
    main()
