def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a

def main():
    s = 0
    for _ in range(1000000):
        s += fib(40)
    print(s % 10)

if __name__ == "__main__":
    main()
