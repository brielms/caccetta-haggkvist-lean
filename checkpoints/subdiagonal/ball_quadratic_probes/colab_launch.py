"""Start a detached job on the Colab VM (run with `colab exec -f`, parameters via --env JOB=<name> ARGS=<args>)."""
import os, subprocess
job = os.environ.pop("JOB"); args = os.environ.pop("ARGS", "")
cmd = f"python3 -u /content/{job}.py {args} > /content/{job}.log 2>&1; echo $? > /content/{job}.rc"
p = subprocess.Popen(["bash", "-lc", cmd], start_new_session=True, stdin=subprocess.DEVNULL,
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
open(f"/content/{job}.pid", "w").write(str(p.pid))
print("started", job, "pid", p.pid, "cpus", os.cpu_count(), flush=True)
