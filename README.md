# Infinitely many solutions of x^y y^z = z^x with x ≠ z: a counterexample to a conjecture of Z.-W. Sun (MathOverflow 387042)

**Status: preliminary (v0.1.0).** The four new solutions and the one-parameter family below are machine-checked in
Lean. The second family and the general reduction are short paper arguments, not in Lean. No literature search
beyond a web search has been done yet.

## 1. The question

MathOverflow [387042](https://mathoverflow.net/questions/387042) (Zhi-Wei Sun, 21 March 2021; no answers when
last checked, 28 November 2026) considers

    x^y · y^z = z^x,   x, y, z ∈ {2, 3, …}.                                    (1)

**Conjecture 1** of the question: the only solutions of (1) with x ≠ z are

    (8,2,2), (9,3,3), (4,2,8), (16,4,32), (128,64,32), (512,256,32), (686,392,98).

(Conjecture 2 of the same question, on w^x + x^y + y^z = z^w, is not addressed here. The two comments on the
question concern Conjecture 2.)

## 2. Result

**Conjecture 1 is false.** The following are solutions with x ≠ z that are not in the list:

| (x, y, z) | factorisation |
|---|---|
| (1875, 1125, 375) | (3·5⁴, 3²·5³, 3·5³) |
| (3375, 1875, 1125) | (3³·5³, 3·5⁴, 3²·5³) |
| (25600, 16000, 6400) | (2¹⁰·5², 2⁷·5³, 2⁸·5²) |
| (31104, 20736, 5184) | (2⁷·3⁵, 2⁸·3⁴, 2⁶·3⁴) |

**In fact there are infinitely many.** For every integer u ≥ 3,

    z = u^(u−2) (u − 2),   x = u z,   y = (u − 2) z                            (2)

solves (1) with x ≠ z: indeed x^y y^z = u^((u−2)z) z^((u−2)z) (u−2)^z z^z = (u^(u−2)(u−2))^z z^((u−1)z) = z^(uz).
u = 3, 4, 5, 6 give (9,3,3), (128,64,32), (1875,1125,375), (31104,20736,5184); u = 7 gives
(588245, 420175, 84035).

**Observation (paper, not in Lean).** Writing x = u z, y = v z with rationals u, v > 0, equation (1) becomes

    z^(u − v − 1) = v · u^v.                                                     (3)

Family (2) is the case u − v − 1 = 1 with u an integer. The case u − v − 1 = 2, u = m² + 3 with m even, gives a
second infinite family z = u^((u−3)/2) m, x = u z, y = (u − 3) z: m = 2 is Sun's (686, 392, 98), and m = 4, 6 give
new solutions (checked numerically). The other listed and new solutions correspond to rational u, v:
(3375,1875,1125) to u = 3, v = 5/3; (25600,16000,6400) to u = 4, v = 5/2; (16,4,32) to u = 1/2, v = 1/8. We make
no claim about a complete description of the solutions of (3) in integers.

**What is not claimed.** We do not claim the list in §2 (or the two families) is complete; other solutions may exist.

## 3. How the four solutions were found

`code/search.py` (Python 3 with no dependencies) enumerates all triples x, y, z ≤ B whose prime factors lie in a
set S of at most three primes from {2, 3, 5, 7, 11, 13}, and tests (1) exactly through the valuation equations
y·v_p(x) + z·v_p(y) = x·v_p(z) for p ∈ S. It is a search over smooth numbers only, not an exhaustive search over
all triples ≤ B. `code/search-B200000.out` is the output of `python3 code/search.py 200000`: the seven listed
solutions and the four new ones.

## 4. Lean check

`Check.lean` is a single file for Lean v4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`
(the version used by Left to Solve / formal-conjectures). It proves the four identities, the family (2) for all
u = k + 2, and the negation of Conjecture 1 in exactly the form of the Left to Solve statement `mo-387042`. With
that Mathlib on the path: `lake env lean Check.lean`. `BUILD-LOG.txt` records the run: the identities use only
`propext`, and the negation uses `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no added axioms, no
`native_decide`.

## 5. Credit

The question and Conjecture 1 are Zhi-Wei Sun's (MathOverflow 387042, CC BY-SA 4.0). The text, search and Lean
code were written by Claude Code agents directed by the author, who is responsible for the work.

## License

Apache-2.0 (code and text of this repository).
