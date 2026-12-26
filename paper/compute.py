"""Compare a signed feasible combination with every atom exactly."""

# Standard Library
from fractions import Fraction

# First Party
from ouropen_emit import Emitter


def main():
    signs = (-1, -1, -1, 1, 1)
    p = len(signs)
    scores = [Fraction(x * x, p) for x in signs]
    scores.append(Fraction(sum(signs)**2, p**2))
    coeff = [Fraction(p + 1, p**2)] * p + [Fraction(-1, p)]
    value = sum(a * b for a, b in zip(coeff, scores, strict=True))
    out = Emitter()
    out.check('trace', sum(coeff) == 1)
    out.check('positive', coeff[0] + coeff[-1] > 0 and coeff[0] > 0)
    out.check('strict', value > max(scores))
    out.emit('advantage', value - max(scores), note='Exact score surplus')
    out.save()


if __name__ == '__main__':
    main()
