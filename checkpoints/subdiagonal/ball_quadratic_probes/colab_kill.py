"""Stop a detached job (run with `colab exec -f`, --env JOB=<name>)."""
import os, signal
job = os.environ.pop("JOB"); pid = int(open(f"/content/{job}.pid").read())
try:
    os.killpg(pid, signal.SIGTERM); print("stopped", job, pid)
except ProcessLookupError:
    print("not running", job, pid)
