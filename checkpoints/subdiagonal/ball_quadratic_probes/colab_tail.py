"""Print status and the tail of a detached job's log (run with `colab exec -f`, --env JOB=<name> [--env N=<lines>])."""
import os, subprocess
job = os.environ.pop("JOB"); n = int(os.environ.pop("N", "40"))
pid = open(f"/content/{job}.pid").read().strip()
alive = subprocess.run(["ps", "-p", pid, "-o", "etime="], capture_output=True, text=True).stdout.strip()
rc = open(f"/content/{job}.rc").read().strip() if os.path.exists(f"/content/{job}.rc") else None
print(f"[{job}] running etime={alive}" if alive else f"[{job}] exited rc={rc}")
print(subprocess.run(["tail", "-n", str(n), f"/content/{job}.log"], capture_output=True, text=True).stdout, flush=True)
