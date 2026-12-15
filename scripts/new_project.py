"""Start a separate Palomar project using a pinned, working Lake environment."""
import argparse
import json
from pathlib import Path
import re
import shutil
from snapshot import snapshot

root = Path(__file__).resolve().parents[1]
base = root / 'prescribed-characteristic-polynomial'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('slug')
cli.add_argument('namespace')
cli.add_argument('targets', nargs='+', help='Unqualified declaration names')
cli.add_argument('--template', type=Path, required=True, help='Official PalomarTemplate checkout')
cli.add_argument('--site', type=Path, default=root.parent / 'lucablanchi.it')
cli.add_argument('--revision', default='HEAD')
args = cli.parse_args()
if not re.fullmatch('[a-z0-9]+(-[a-z0-9]+)*', args.slug):
    cli.error('Choose the paper slug')
if not re.fullmatch('[A-Z][a-zA-Z0-9]*', args.namespace) or not all(
        re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*', name) for name in args.targets):
    cli.error('Use a simple namespace and target names')
if len(set(args.targets)) != len(args.targets):
    cli.error('Duplicate target')

template = (args.template / 'formalization.yaml').read_text()
if 'TEMPLATE' not in template:
    cli.error('Expected an unfilled formalization.yaml')
folder = root / args.slug
if folder.exists():
    cli.error(f'{folder} already exists')
snapshot(folder, args.site, args.revision)
ns = args.namespace
targets = [ns+'.'+name for name in args.targets]
for filename in ('lean-toolchain','compare.sh'):
    shutil.copy2(base / filename, folder / filename)
manifest = json.loads((base / 'lake-manifest.json').read_text())
manifest['name'] = ns
revision = next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib')
(folder / 'lake-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
(folder / 'lakefile.toml').write_text(f'''name = "{ns}"
version = "0.1.0"
defaultTargets = ["Solution", "Challenge"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{revision}"

[[lean_lib]]
name = "Proofs"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
''')
config = json.loads((base / 'comparator.json').read_text())
config['theorem_names'] = targets
(folder / 'comparator.json').write_text(json.dumps(config, indent=2)+'\n')
(folder / 'formalization.yaml').write_text(template)
(folder / 'Proofs.lean').write_text('module\n\npublic section\nnamespace '+ns+'\n\nend '+ns+'\n')
for name in ('Challenge','Solution'):
    imports = 'public import Proofs\n' if name=='Solution' else ''
    (folder / (name+'.lean')).write_text('module\n\n'+imports+'@[expose] public section\nnamespace '+ns+
        '\n\n'+''.join('-- TODO: theorem '+t+'\n' for t in args.targets)+'\nend '+ns+'\n')
(folder / 'CheckAxioms.lean').write_text('module\n\nimport Solution\n\n'+
    ''.join('#print axioms '+t+'\n' for t in targets))
(folder / 'README.md').write_text('# '+args.slug+'\n\n[Manuscript](paper/main.tex)\n\nDraft. Fill in scope, limitations, credits and build instructions.\n\n'
    '| Paper statement | Lean declaration | Proof differences |\n| --- | --- | --- |\n'+
    ''.join('| TODO | '+t+' | TODO |\n' for t in targets))
print('Draft only. Complete the targets and formalization.yaml before verification:', folder)
