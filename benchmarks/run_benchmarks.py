#!/usr/bin/env python3
import os
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = [
    "lib/ccc.yu", "lib/ccc-x86_64.yu",
    "lib/bits.yu", "lib/bits-x86_64.yu",
    "lib/io.yu", "lib/io-x86_64.yu",
    "lib/elaborates.yu",
]

def run_measured(cmd):
    t0 = time.perf_counter()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    _, status, ru = os.wait4(p.pid, 0)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    out = p.stdout.read().decode().strip()
    if status != 0:
        err = p.stderr.read().decode()
        raise RuntimeError(f"cmd failed ({status}): {cmd}\n{err}")
    return elapsed_ms, ru.ru_maxrss, out

def main():
    os.makedirs("/tmp/yuta-bench", exist_ok=True)
    # Build yuta benchmark
    yuta_asm = "/tmp/yuta-bench/fib.asm"
    yuta_bin = "/tmp/yuta-bench/fib_yuta"
    subprocess.check_call([os.path.join(ROOT, "yuta")] + [os.path.join(ROOT, l) for l in LIBS] + [os.path.join(ROOT, "benchmarks/fib.yu"), "-o", yuta_asm])
    subprocess.check_call([os.path.join(ROOT, "gasm"), yuta_asm, "-o", yuta_bin])

    # Build C benchmark
    c_bin = "/tmp/yuta-bench/fib_c"
    subprocess.check_call(["cc", "-O2", os.path.join(ROOT, "benchmarks/fib.c"), "-o", c_bin])

    targets = [
        ("yuta (ELF64)", [yuta_bin]),
        ("C (-O2)",      [c_bin]),
        ("JS (Node.js)", ["node", os.path.join(ROOT, "benchmarks/fib.js")]),
        ("Python 3",     ["python3", os.path.join(ROOT, "benchmarks/fib.py")]),
    ]

    print(f"{'Language':<16} {'Time (ms)':>12} {'Peak RSS (KB)':>15} {'Output':>8}")
    print("-" * 55)
    for name, cmd in targets:
        ms, rss, out = run_measured(cmd)
        print(f"{name:<16} {ms:>12.2f} {rss:>15d} {out:>8}")

if __name__ == "__main__":
    main()
