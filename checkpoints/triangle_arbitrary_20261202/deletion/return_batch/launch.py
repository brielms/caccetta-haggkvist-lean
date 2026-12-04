"""Submit a batch group and return immediately. A live PID prevents duplicate submission."""
import os
from pathlib import Path
import subprocess
import sys

base = Path('/content/return-batch')
os.chdir(base)
group = sys.argv[1]
commands = {
    'solver': 'python3 -c "from ortools.sat.python import cp_model" || python3 -m pip install -q ortools; python3 -u solvers.py puncture >puncture.log 2>&1 & p=$!; python3 -u solvers.py frontier >frontier.log 2>&1 & f=$!; wait "$p"; a=$?; wait "$f"; b=$?; exit $((a || b))',
    'adversary': 'python3 -u adversary.py',
    'factor': 'python3 -u factor.py',
    'retry': 'python3 -u adversary.py retry',
    'deficit': 'python3 -u deficit.py',
    'moves': 'python3 -u moves.py',
    'tail': 'python3 -u tails.py && python3 -u validate.py',
}
pidfile = Path(group+'.pid')
if pidfile.exists() and Path('/proc',pidfile.read_text().strip()).exists():
    print('Existing process',pidfile.read_text())
else:
    rc = Path(group+'.rc')
    rc.unlink(missing_ok=True)
    with open(group+'.log','w') as log:
        p = subprocess.Popen(['bash','-c','( '+commands[group]+' ); echo $? > '+str(rc)],
                             stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    pidfile.write_text(str(p.pid))
    print(group,p.pid)
