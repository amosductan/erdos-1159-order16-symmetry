"""Outside runner for the clean-room decide.py (written by the Claude session; passes it nothing but the instance file).
py -3.11 runner.py [WORKERS]   Runs every instance not yet in runner_log.jsonl as ok. Enforces 4 GiB per process tree and a wall limit."""
import json, subprocess, sys, time, glob, os, threading, psutil
HERE = os.path.dirname(os.path.abspath(__file__)); LOG = os.path.join(HERE, "runner_log.jsonl"); MEM = 4 * 2**30; WALL = 4 * 3600
lock = threading.Lock()
done = {json.loads(l)["instance"] for l in open(LOG) if json.loads(l)["status"] == "ok"} if os.path.exists(LOG) else set()
todo = [f for f in sorted(glob.glob(os.path.join(HERE, "sources", "instances", "inst*.txt"))) if os.path.basename(f)[:-4] not in done]
def work():
    while True:
        with lock:
            if not todo: return
            f = todo.pop(0)
        name = os.path.basename(f)[:-4]; t = time.time(); peak = 0; status = "ok"
        p = subprocess.Popen([sys.executable, "decide.py", f"sources/instances/{name}.txt"], cwd=HERE, stdout=open(os.path.join(HERE, f"out_{name}.log"), "w"), stderr=subprocess.STDOUT)
        ps = psutil.Process(p.pid)
        while p.poll() is None:
            try: rss = ps.memory_info().rss + sum(c.memory_info().rss for c in ps.children(recursive=True))
            except psutil.Error: rss = 0
            peak = max(peak, rss)
            if rss > MEM or time.time() - t > WALL:
                status = "killed: memory" if rss > MEM else "killed: time"
                for c in ps.children(recursive=True): c.kill()
                p.kill(); break
            time.sleep(2)
        if status == "ok" and p.returncode != 0: status = f"failed: exit {p.returncode}"
        with lock:
            open(LOG, "a").write(json.dumps(dict(instance=name, status=status, wall_seconds=round(time.time() - t, 1), peak_mib=round(peak / 2**20), ended=time.strftime("%Y-%m-%d %H:%M:%S"))) + "\n")
            print(time.strftime("%H:%M"), name, status, round(time.time() - t), "s", flush=True)
ts = [threading.Thread(target=work) for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 3)]
[t.start() for t in ts]; [t.join() for t in ts]; print("runner finished", flush=True)
