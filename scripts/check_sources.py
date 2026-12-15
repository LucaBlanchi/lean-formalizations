"""Fast local checks. This does not run Lake, Comparator or validate the YAML schema."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
errors = []
for path in root.rglob('*.lean'):
    if {'.lake', '.git'}.intersection(path.relative_to(root).parts):
        continue
    if path.is_symlink() or not path.is_file():
        errors.append(str(path))
        continue
    text = path.read_text()
    challenge = path.name == 'Challenge.lean'
    if (text.count('\n') + int(not text.endswith('\n')) > (1000 if challenge else 10000)
            or (challenge and path.stat().st_size > 100 * 1024)):
        errors.append(f'Oversized source {path}')
    if path.name != 'lakefile.lean' and not re.match(r'\s*(?:(?:--[^\n]*\n|/-(?![!/]).*?-/)\s*)*module\b', text, re.S):
        errors.append(f'Check module header {path}')

for folder in [root/s for s in sys.argv[1:]] or sorted(p.parent for p in root.glob('*/lakefile.toml')):
    for name in ['lean-toolchain','lake-manifest.json','formalization.yaml','comparator.json','README.md']:
        if not (folder/name).is_file():
            errors.append(f'Missing {folder/name}')
    if not (folder/'comparator.json').is_file():
        continue
    cfg = json.loads((folder/'comparator.json').read_text())
    if not cfg['theorem_names'] or set(cfg['permitted_axioms']) != {'propext','Quot.sound','Classical.choice'}:
        errors.append(f'Check targets and axioms in {folder}')
    for key in ('challenge_module','solution_module'):
        file = folder / (cfg[key].replace('.','/')+'.lean')
        if not file.exists() or '-- TODO: theorem' in file.read_text():
            errors.append(f'Incomplete {file}')
    if (folder/'formalization.yaml').exists() and 'TEMPLATE' in (folder/'formalization.yaml').read_text():
        errors.append(f'Unfinished metadata in {folder}')
if errors:
    raise SystemExit('\n'.join(errors))
print('Source checks passed. Build, audit and run Comparator separately.')
