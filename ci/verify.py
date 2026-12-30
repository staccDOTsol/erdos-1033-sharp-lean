"""Strict Lean 4.37.1 standalone module gate. Run at checkout root."""
from hashlib import sha256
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
ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path('SHA256SUMS.txt')
REPORTS = {'Erdos1033Next.lean': 'NEXT_STEP_RESULT.md',
           'Erdos1033NextV2.lean': 'NEXT_STEP_RESULT_V2.md'}
STATEMENTS = 'ci/Statements.lean'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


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
    def fail(error):
        raise error

    files = set()
    for directory, dirs, names in os.walk('.', onerror=fail):
        if directory == '.':
            dirs[:] = [d for d in dirs if d != '.git']
            names = [f for f in names if f != '.git']
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        for name in names:
            path = Path(directory, name)
            require(path.is_file(), f'not a regular file: {path}')
            files.add(str(path))
    listed = set()
    manifest = MANIFEST.read_bytes()
    require(manifest.endswith(b'\n') and b'\r' not in manifest, 'manifest must use LF')
    for line in manifest.decode('ascii').splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  ([a-zA-Z0-9_./-]+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    required = {WORKFLOW, CONTRACT, 'ci/verify.py', 'ci/replay.py', STATEMENTS, 'lean-toolchain'}
    require(required <= listed, f'gate files missing: {required - listed}')
    command = ['sha256sum'] if shutil.which('sha256sum') else ['shasum', '-a', '256']
    subprocess.run([*command, '--check', '--strict', str(MANIFEST)], check=True)
    return listed, manifest


# Inspect compiled declarations directly, independently of any #print output.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    let info ← getConstInfo name
    -- Lean generates a runtime tag reader for multi-constructor enums.
    -- Verify its owner, compiler registration and body, never just a suffix.
    if info.isUnsafe then
      let .str owner "_impl" := name | throwError "unsafe declaration {name}"
      let some ind := isCtorIdxCore? env owner | throwError "unexpected owner {owner}"
      let .defnInfo defn := info | throwError "unexpected implementation {name}"
      let .lam _ ty body _ := defn.value | throwError "unexpected definition {name}"
      unless Compiler.getImplementedBy? env owner == some name &&
             ty == mkConst ind.name &&
             body == mkApp2 (mkConst ``getObjTagNat [Level.one]) ty (mkBVar 0) do
        throwError "unexpected runtime code {name}"
      logInfo m!"Verified compiler tag reader {name}"
    match info with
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


def check_source(path):
    # This project needs no string literals, metaprogramming or local
    # option overrides. Strip nested block and line comments for this scan.
    text = Path(path).read_text(encoding='utf-8')
    code = []
    depth = i = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
            code.append(' ')
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and text.startswith('--', i):
            i = text.find('\n', i)
            if i == -1:
                break
        else:
            if not depth:
                code.append(text[i])
            i += 1
    code = ''.join(code)
    require(not depth and '"' not in code, f'{path}: unsupported source syntax')
    bad = re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|axioms?Decl|unsafe|partial|'
                    r'extern|implemented_by|run_cmd|elab|macro|initialize|opaque|prelude)\b', code)
    require(not bad, f'{path}: forbidden code {bad}')
    require(code.count('set_option') == 1 and '\nset_option autoImplicit false\n' in code,
            f'{path}: unexpected Lean options')
    imports = re.findall(r'\bimport\b[^\n]*', code)
    allowed = ['import Erdos1033Sharp', 'import Erdos1033Next', 'import Erdos1033NextV2']
    require(imports == (allowed if path == STATEMENTS else []), f'{path}: unexpected imports')
    require('#' not in re.sub(r'^#print axioms [\w.]+$', '', code, flags=re.M),
            f'{path}: unexpected command')


def compile_proofs(proofs, temp):
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    version = subprocess.check_output(['lean', '--short-version'], cwd=build, env=env, timeout=60)
    require(version.strip() == b'4.37.1', f'unexpected Lean version {version!r}')
    subprocess.run(['lean', '--version'], cwd=build, env=env, check=True, timeout=60)
    lean = ['lean', '-j2', '-DwarningAsError=true', '-DautoImplicit=false']
    for path, expected in proofs.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*(/[a-zA-Z][a-zA-Z0-9_]*)*\.lean', path),
                f'unsupported module path {path}')
        require(isinstance(expected, dict) and expected, f'empty theorem map in {path}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        module = path[:-5].replace('/', '.')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        print(f'Compiling {path}', flush=True)
        run = subprocess.run([*lean, '-o', path[:-5] + '.olean', path],
                             cwd=build, env=env, capture_output=True, timeout=1200)
        require(run.returncode == 0 and not run.stderr, (run.stdout + run.stderr)[-4000:])
        if path in REPORTS:
            # The reports include verbatim #print axioms transcripts. They
            # must agree with today's run, independently of the kernel probe.
            transcript = b'```text\n' + run.stdout + b'```'
            report = Path(REPORTS[path]).read_bytes()
            require(run.stdout and report.count(transcript) == 1,
                    f'{path}: report transcript mismatch')
            require(sha256(dest.read_bytes()).hexdigest().encode() in report,
                    f'{path}: report source digest mismatch')
        else:
            require(not run.stdout, f'{path}: unexpected output {run.stdout[:500]!r}')
        probe = temp / 'BackfillAudit.lean'
        probe.write_text(PROBE.replace('MODULE', module), encoding='utf-8')
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*lean, probe.name], cwd=temp, env=env, check=True, timeout=240)
        observed = unique(json.loads(result.read_bytes()))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)


def smoke(tests, sources, temp):
    require(isinstance(tests, list) and len(tests) == len(sources), 'wrong companion count')
    pending = sources.copy()
    for index, test in enumerate(tests):
        require(test.keys() == {'source', 'args', 'stdout_sha256', 'stdout_lines',
                                'stdout_bytes', 'stderr'}, f'bad smoke entry {index}')
        src = test['source']
        require(src in pending and test['args'] == [] and test['stderr'] == '',
                f'bad or duplicate invocation {index}')
        pending.remove(src)
        if src.lower().endswith('.py'):
            program = [sys.executable, '-I', '-B', src]
        else:
            binary = temp / f'companion{index}'
            subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-Wextra',
                            '-Werror', str(ROOT / src), '-o', str(binary)],
                           check=True, timeout=240)
            program = [str(binary)]
        run = subprocess.run(program, capture_output=True, timeout=300, stdin=subprocess.DEVNULL)
        out = run.stdout
        require(run.returncode == 0 and not run.stderr, (out + run.stderr)[-2000:])
        digest = sha256(out).hexdigest()
        lines = out.count(b'\n')
        print(f'{src} {lines} lines, {len(out)} bytes, sha256 {digest}', flush=True)
        require(out.strip() and out.endswith(b'\n') and lines == test['stdout_lines']
                and len(out) == test['stdout_bytes'] and digest == test['stdout_sha256'],
                f'{src}: output mismatch {out[:2000]!r}')
        if src == 'ci/replay.py':
            intervals = [line.split(' ', 1)[1] for line in out.decode().splitlines() if ' [' in line]
            readme = Path('README.md').read_text(encoding='utf-8')
            displayed = re.findall(r'\| `(\[\d+\.\d+, \d+\.\d+\])` \|$', readme, re.M)
            require(len(intervals) == 6 and intervals == displayed,
                    'README enclosure mismatch')
        sys.stdout.buffer.write(out)
        sys.stdout.flush()
        extra = subprocess.run([*program, '--unexpected'], capture_output=True,
                               timeout=300, stdin=subprocess.DEVNULL)
        require(extra.returncode > 0 and not extra.stdout and extra.stderr,
                f'{src}: invalid argument did not fail cleanly')
    require(not pending, f'untested companions {pending}')


def main():
    require(len(sys.argv) == 1 and sys.flags.isolated and sys.dont_write_bytecode,
            'usage: python3 -I -B ci/verify.py')
    require(Path.cwd() == ROOT, 'run from the repository root')
    files, manifest = integrity()
    try:
        require(Path('lean-toolchain').read_bytes() == (PIN + '\n').encode(), 'wrong Lean pin')
        contract = json.loads(Path(CONTRACT).read_bytes(), object_pairs_hook=unique)
        require(contract.keys() == {'proofs', 'smoke', 'source_sha256'}, 'invalid contract keys')
        proofs = contract['proofs']
        require(isinstance(proofs, dict) and set(proofs) == {f for f in files if f.endswith('.lean')},
                'proofs must enumerate every Lean source exactly once')
        sources = {f for f in files if f.lower().endswith(('.py', '.cpp', '.cc', '.cxx', '.c'))}
        sources.remove('ci/verify.py')
        for path in proofs:
            check_source(path)
        # Regenerating the manifest alone cannot silently change a definition,
        # replace the independent checks, or change how a witness gets replayed.
        reviewed = {f: sha256(Path(f).read_bytes()).hexdigest() for f in sources | set(proofs)}
        require(reviewed == contract['source_sha256'], 'source differs from reviewed contract')
        with tempfile.TemporaryDirectory() as scratch:
            temp = Path(scratch)
            smoke(contract['smoke'], sources, temp)
            compile_proofs(proofs, temp)
    finally:
        require(integrity() == (files, manifest), 'checkout files or manifest changed')


if __name__ == '__main__':
    main()
