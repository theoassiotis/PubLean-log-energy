"""Validate the logarithmic-energy source snapshot without invoking Lean or Comparator."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
import sys
sys.dont_write_bytecode = True
from lean_lex import spans, token_hash, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
if not __debug__:
    raise SystemExit('Run Python without optimization.')

def load(name):
    return json.loads((ROOT / name).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest), name
        p = ROOT / name
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not set(p.relative_to(ROOT).parts) & {'.lake', '.git', '__pycache__'}}
    assert actual == set(expected) | {'verification/files.sha256'}, sorted(actual ^ (set(expected) | {'verification/files.sha256'}))
    assert not (ROOT / '.github').exists()
    manifest = load('verification/lean-sources.json')
    for name, info in manifest.items():
        assert token_hash((ROOT / name).read_text()) == info['executable_token_sha256'], name
    owned = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'LogEnergyPilot').rglob('*.lean')}
    assert owned | {'LogEnergyPilot.lean', 'comparators/Challenge.lean', 'comparators/Solution.lean'} == set(manifest)
    holes = []
    for name in set(manifest) | {'verification/Check.lean'}:
        for kind, text in spans((ROOT / name).read_text()):
            if kind == 'identifier' and text in {'sorry', 'admit', 'axiom'}:
                holes.append((name, text))
    assert holes == [('comparators/Challenge.lean', 'sorry')] * 5, holes
    lock = load('lake-manifest.json')
    for p in lock['packages']:
        assert p['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', p['rev']), p
        assert p['url'].startswith(('https://github.com/leanprover/', 'https://github.com/leanprover-community/')), p
    cfg = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    assert cfg['require'][0]['rev'] == lock['packages'][0]['rev']
    config = load('comparators/comparator.json')
    ledger = load('verification/statements.json')['statements']
    names = {s['declaration'] for s in ledger}
    assert set(config['theorem_names']) == names and len(names) == 5
    assert set(config['permitted_axioms']) == ALLOWED_AXIOMS
    assert not config.get('definition_names')
    assert config['challenge_module'] == 'comparators.Challenge'
    assert config['solution_module'] == 'comparators.Solution'
    text = (ROOT / 'comparators/Challenge.lean').read_text()
    for s in ledger:
        name = s['declaration'].rsplit('.', 1)[1]
        start = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', text).start()
        end = text.index(' := by', start)
        assert token_hash(text[start:end]) == s['signature_token_sha256']
    solution = (ROOT / 'comparators/Solution.lean').read_text()
    for statement in ledger:
        name = statement['declaration'].rsplit('.', 1)[1]
        start = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', solution).start()
        end = start + re.search(r' :=\n  LogEnergyPilot', solution[start:]).start()
        assert token_hash(solution[start:end]) == statement['signature_token_sha256']
    source = load('verification/source.json')
    canonical = json.dumps(manifest, sort_keys=True, separators=(',', ':')).encode()
    assert hashlib.sha256(canonical).hexdigest() == source['mathematical_source_sha256']
    assert source['external_packages'] == [{k: p[k] for k in ['name','url','rev']} for p in lock['packages']]
    assert (ROOT / 'lean-toolchain').read_text().strip() == source['lean']
    assert not source['local_packages']
    # Verify the project import closure is present, without following external Mathlib imports.
    for name in manifest:
        for module in re.findall(r'^import\s+(\S+)', (ROOT / name).read_text(), re.M):
            if module.startswith('LogEnergyPilot'):
                assert (ROOT / (module.replace('.', '/') + '.lean')).is_file(), (name, module)
    print(f'PASS: {len(expected)} payload hashes and exact inventory.')
    print(f'PASS: {len(manifest)} mathematical Lean token contracts and complete project import closure.')
    print('PASS: five exact challenge signatures, isolated placeholders, unchanged public dependency pins.')

def axiom_log(path):
    text = Path(path).read_text()
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    found = set()
    for name, raw in reports:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= ALLOWED_AXIOMS, name
        found.add(name)
    assert {s['declaration'] for s in load('verification/statements.json')['statements']} <= found
    print('PASS: all five required axiom reports.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axiom_log(args.axiom_log)
