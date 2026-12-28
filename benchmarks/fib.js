function fib(n) {
  let a = 0n, b = 1n;
  for (let i = 0; i < n; i++) {
    const t = a + b;
    a = b;
    b = t;
  }
  return a;
}

let s = 0n;
for (let i = 0; i < 1000000; i++) {
  s += fib(40);
}
console.log((s % 10n).toString());
