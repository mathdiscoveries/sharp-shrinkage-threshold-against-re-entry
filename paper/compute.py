"""Test the two examples by the exchange criterion."""

# Standard Library
from fractions import Fraction

# First Party
from ouropen_emit import Emitter


def valid(cap, delta, gram, returns, time, weights):
    if sum(weights) != 1 or not all(0 <= w <= cap for w in weights):
        return False
    gradient = []
    for w, row, mu in zip(weights, gram, returns):
        risk = sum(x * y for x, y in zip(row, weights))
        gradient.append(time * mu - delta * w - (1 - delta) * risk)
    receivers = [g for g, w in zip(gradient, weights) if w < cap]
    donors = [g for g, w in zip(gradient, weights) if w > 0]
    return max(receivers) <= min(donors)


def main():
    out = Emitter()
    four = ((1, 1, 0, 0), (1, 1, 0, 0), (0, 0, 1, -1), (0, 0, -1, 1))
    three = ((1, 1, -1), (1, 1, -1), (-1, -1, 1))
    cases = [
        (four, Fraction(1, 2), Fraction(1, 2), (Fraction(1, 3), 1, 0, 0), 8,
         [(2, (1, 9, 7, 7)), (3, (0, 2, 1, 1)), (4, (1, 15, 7, 7))]),
        (three, Fraction(3, 4), Fraction(3, 4), (0, 12, -1), 40,
         [(1, (23, 91, 56)), (2, (0, 3, 1)), (3, (1, 150, 49))]),
    ]
    count = 0
    for gram, cap, delta, returns, scale, samples in cases:
        for step, nums in samples:
            weights = [Fraction(x, sum(nums)) for x in nums]
            time = Fraction(step, scale)
            count += 1
            out.check('exchange_' + str(count),
                      valid(cap, delta, gram, returns, time, weights))
    out.emit('portfolios', count, note='Exact portfolio checks')
    out.save()


if __name__ == '__main__':
    main()
