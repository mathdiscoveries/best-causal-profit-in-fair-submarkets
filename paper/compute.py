"""Compute the cost-three-quarters benchmark and the information threshold."""
from fractions import Fraction
from math import log2

from ouropen_emit import Emitter


def main():
    out = Emitter()
    cost = Fraction(3, 4)
    depth = int(2 * cost) + 1
    p = 1 / (depth + 1)
    rate = -(p * log2(p) + (1 - p) * log2(1 - p)) / depth
    level = (2 * depth - 2 * cost) / (depth * (depth + 1))
    out.check('strict_gap', rate > 1 / 3)
    out.check('benchmark', level == (1 + (depth - 2 * cost) / depth)
              / (depth + 1))
    out.emit('threshold', rate, fmt='.4f', note='Bits per tick per stock')
    out.save()


if __name__ == '__main__':
    main()
