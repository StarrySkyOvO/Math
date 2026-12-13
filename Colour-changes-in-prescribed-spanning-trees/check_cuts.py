"""Independent checks for Colour changes in prescribed spanning trees.
Python 3.10+, standard library only. Run: python check_cuts.py

The dynamic program works with the ordinary adjacency relation of a rooted
tree. It does not use the paired-vertex weights or the dyadic estimate.
Bit 1 means the vertex is in the specified part of the cut.
"""
from functools import cache
from itertools import product

# A rooted tree is the tuple of its rooted branches; () is one vertex.
LEAF = ()


def fan(m, r=0):
    return (LEAF,) * r + ((LEAF, LEAF),) * m


@cache
def subdivided(m):
    """Subdivide all edges of the evenly split m-vertex binary tree."""
    assert m > 0
    return tuple((subdivided(t),) for t in ((m - 1) // 2, m // 2) if t)


def binary(n):
    return subdivided((n + 1) // 2) + ((LEAF,) if n % 2 == 0 else ())


@cache
def order(t):
    return 1 + sum(map(order, t))


@cache
def table(t, parent, bit):
    """Minimum cost by number of ones for given parent bit and root bit.

    The external parent is excluded from size and cost. The value -1
    denotes absence of a parent. A mask records all bits seen at neighbours
    of the root so far. A mask of 3 adds exactly one mixed vertex.
    """
    mask = 0 if parent < 0 else 1 << parent
    dp = {(bit, mask): 0}
    large = order(t) + 1
    for child in t:
        new = {}
        for child_bit in (0, 1):
            child_cost = table(child, bit, child_bit)
            seen = 1 << child_bit
            for (a, flags), a_cost in dp.items():
                for b, b_cost in child_cost.items():
                    key = a + b, flags | seen
                    cost = a_cost + b_cost
                    if cost < new.get(key, large):
                        new[key] = cost
        dp = new
    result = {}
    for (a, flags), cost in dp.items():
        result[a] = min(result.get(a, large), cost + int(flags == 3))
    return result


def minima(t):
    """Entry s is the minimum over all labellings with s ones."""
    n = order(t)
    result = [n + 1] * (n + 1)
    for bit in (0, 1):
        for s, cost in table(t, -1, bit).items():
            result[s] = min(result[s], cost)
    assert max(result) <= n and result == result[::-1]
    return result


def brute(t):
    """A separate exhaustive check. Score incident edge colours directly."""
    edges = []

    def visit(tree, first):
        j = first + 1
        for child in tree:
            edges.append((first, j))
            j = visit(child, j)
        return j

    n = visit(t, 0)
    assert n == order(t) and len(edges) == n - 1
    result = [n + 1] * (n + 1)
    for bits in product((0, 1), repeat=n):
        seen = [0] * n
        for i, j in edges:
            colour = 1 << (bits[i] ^ bits[j])
            seen[i] |= colour
            seen[j] |= colour
        total = sum(bits)
        result[total] = min(result[total], seen.count(3))
    return result


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so that all assertions are active.")
    for n in range(1, 16):
        m, r = divmod(n - 1, 3)
        for tree in (binary(n), fan(m, r)):
            assert order(tree) == n
            assert minima(tree) == brute(tree)
    print("PASS  All part sizes, both families, n=1..15, direct enumeration.")
    for n in range(1, 129):
        m, r = divmod(n - 1, 3)
        k = minima(fan(m, r))[n // 2]
        assert n // 2 <= r + m + 2 * k
        if n % 12 == 1:
            assert k == n // 12
        M = (n + 1) // 2 + 1
        k = minima(binary(n))[M // 3]
        assert n <= (18 * k + 22) * 4 ** k
    print("PASS  Both finite lower bounds for n=1..128.")
    print("    n      S    minimum    maximum over cuts")
    for n in (30, 31, 62, 63, 126, 127, 254, 255, 510, 511, 1022, 1023):
        M = (n + 1) // 2 + 1
        S = M // 3
        f = minima(binary(n))
        k = f[S]
        assert n <= (18 * k + 22) * 4 ** k
        print(f"{n:5d}  {S:5d}  {k:9d}  {max(f):19d}")


if __name__ == "__main__":
    main()

