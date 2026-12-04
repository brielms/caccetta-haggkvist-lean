"""Write the completion receipt on Colab after all detached groups have finished."""
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
from platform import python_version
from common import get, put

groups=('solver','moves','tail','adversary','retry','factor','deficit')
codes={g:int(Path(g+'.rc').read_text()) for g in groups}
assert set(codes.values())=={0}
moves=get('moves')
forward=Counter()
ret=Counter()
for z in moves:
    forward.update(z['forward'])
    ret.update(z['returns'])
assert all(z['status']=='INFEASIBLE' for z in get('adversary'))
assert len(get('two_unit')['width_one'])==9 and len(get('two_unit')['additional'])==3
assert all(c['status']=='INFEASIBLE' for k in ('width_one','additional') for c in get('two_unit')[k])
assert len(get('factor')['input'])==15 and len(get('factor')['catalogue'])==3
assert len(get('validation')['replayed'])==9 and len(get('types'))==2
files=list(Path('results').glob('*.json'))+list(Path('.').glob('*.py'))
hashes={str(p):sha256(p.read_bytes()).hexdigest() for p in files if p.name!='receipt.json'}
put('receipt',dict(python=python_version(),ortools=version('ortools'),networkx=version('networkx'),
                   exit_codes=codes,forward=forward,returns=ret,sha256=hashes))
print(forward)
print(ret)
