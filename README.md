# Infinitely many solutions of x^y y^z = z^x with x ≠ z: a counterexample to a conjecture of Z.-W. Sun (MathOverflow 387042)

**Status: preliminary (v0.1.1).** Machine-checked in Lean: the four solutions outside Sun's list, the
negation of Conjecture 1, family (2) with the bounds x, y, z ≥ 2 and x ≠ z, the infinitude of the solution set,
and the identity behind family (4). The reduction (3) is a short paper argument. The literature search so far is
a web search only; it found no earlier report of these solutions. For background on the related equation
x^y = y^x see Sondow and Marques, arXiv:1108.6096.

The Left to Solve statement of Conjecture 1 is `statements/mo-387042.lean` in
[GuillaumeBAUD-coder/open-math-agents PR #23540](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/23540)
(statement commit `4773ca1a`); `not_conj1` in `Check.lean` proves its negation verbatim.

## 1. The question

MathOverflow [387042](https://mathoverflow.net/questions/387042) (Zhi-Wei Sun, 21 March 2021; no answers when
last checked, 28 November 2026) considers

    x^y · y^z = z^x,   x, y, z ∈ {2, 3, …}.                                    (1)

**Conjecture 1** of the question: the only solutions of (1) with x ≠ z are

    (8,2,2), (9,3,3), (4,2,8), (16,4,32), (128,64,32), (512,256,32), (686,392,98).

(Conjecture 2 of the same question, on w^x + x^y + y^z = z^w, is not addressed here. The two comments on the
question concern Conjecture 2.)

## 2. Result

**Conjecture 1 is false.** The following solutions with x ≠ z lie outside Sun's list:

| (x, y, z) | factorisation |
|---|---|
| (1875, 1125, 375) | (3·5⁴, 3²·5³, 3·5³) |
| (3375, 1875, 1125) | (3³·5³, 3·5⁴, 3²·5³) |
| (25600, 16000, 6400) | (2¹⁰·5², 2⁷·5³, 2⁸·5²) |
| (31104, 20736, 5184) | (2⁷·3⁵, 2⁸·3⁴, 2⁶·3⁴) |

**In fact there are infinitely many.** For every integer u ≥ 3,

    z = u^(u−2) (u − 2),   x = u z,   y = (u − 2) z                            (2)

solves (1) with x ≠ z: indeed x^y y^z = u^((u−2)z) z^((u−2)z) (u−2)^z z^z = (u^(u−2)(u−2))^z z^((u−1)z) = z^(uz).
For u ≥ 3 we have z ≥ 3, y ≥ 3, x = u z > z, and u is recovered from the triple as x/z, so distinct u give distinct
triples. u = 3, 4 give Sun's (9,3,3) and (128,64,32); u = 5, 6 give (1875,1125,375) and (31104,20736,5184), outside
his list; u = 7 gives (588245, 420175, 84035). (Lean: `family`, `family_solution`, `infinitely_many`.)

**A second family.** Writing x = u z, y = v z, equation (1) is equivalent (for z > 0, taking z-th roots of
positive reals) to

    z^(u − v − 1) = v · u^v.                                                     (3)

Family (2) is the case u − v − 1 = 1 with u an integer. The case u − v − 1 = 2 with u = m² + 3, m a **positive even**
integer, gives

    z = u^(m²/2) m,   x = u z,   y = m² z                                        (4)

since then z² = u^(m²) m² = (u − 3) u^(u−3), and x^y y^z = (u^(m²) m²)^z z^((m²+1) z) = (z²)^z z^((m²+1) z) = z^(uz).
m = 2 gives Sun's (686, 392, 98); m = 4, 6, … give solutions outside his list (m = 4: z = 4·19⁸). (Lean: `family2`
proves the identity for all m = 2j.)

**Where the other solutions sit.** With u = x/z and v = y/z: Sun's (8,2,2) has integer (u, v) = (4, 1)
(u − v − 1 = 2, z² = 4, the case m = 1 of (4), where m²/2 is not an integer but 4 = u^1 is a square);
(512,256,32) has integer (u, v) = (16, 8) (u − v − 1 = 7, 32⁷ = 8·16⁸). The remaining ones have non-integer
rational (u, v): (16,4,32) ↦ (1/2, 1/8), (4,2,8) ↦ (1/2, 1/4), and, outside the list, (3375,1875,1125) ↦ (3, 5/3)
and (25600,16000,6400) ↦ (4, 5/2). We make no claim about a complete description of the integer solutions of (3).

**What is not claimed.** We do not claim that the solutions in §2 and the two families are all the solutions; other solutions may exist.

## 3. How the four solutions were found

`code/search.py` (Python 3 with no dependencies) enumerates all triples x, y, z ≤ B whose prime factors lie in a
set S of at most three primes from {2, 3, 5, 7, 11, 13}, and tests (1) exactly through the valuation equations
y·v_p(x) + z·v_p(y) = x·v_p(z) for p ∈ S. It is a search over smooth numbers only, not an exhaustive search over
all triples ≤ B. `code/search-B200000.out` is the output of `python3 code/search.py 200000`: the seven listed
solutions and the four outside the list.

## 4. Lean check

The repository is a Lake project for Lean v4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`
(the version used by Left to Solve / formal-conjectures), pinned by `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. From a fresh clone, with [elan](https://github.com/leanprover/elan):

```
lake exe cache get   # downloads the compiled Mathlib (several GB)
lake build           # builds Check.lean and prints #print axioms for every theorem
```

`Check.lean` proves: the equation for the four triples (`sol_*`); family (2) as an identity (`family`) and as
solutions with x, y, z ≥ 2 and x ≠ z for u ≥ 3 (`family_solution`); that the set of solutions with x, y, z ≥ 2 and
x ≠ z is infinite (`infinitely_many`); the identity behind family (4) (`family2`); and the negation of
Conjecture 1 exactly as stated on Left to Solve (`not_conj1`). `BUILD-LOG.txt` records a build from a fresh clone.
Axioms: `propext` only for the identities; `propext`, `Classical.choice`, `Quot.sound` for the others. No `sorry`,
no added axioms, no `native_decide`.

## 5. Credit

The question and Conjecture 1 are Zhi-Wei Sun's (MathOverflow 387042, CC BY-SA 4.0). Background on x^y = y^x:
J. Sondow and D. Marques, "Algebraic and transcendental solutions of some exponential equations", arXiv:1108.6096.
The four triples outside the list were first found by the search in `code/` (28 November 2026). The text, search and Lean
code were written by Claude Code agents directed by the author, who is responsible for the work.

## License

Apache-2.0 (code and text of this repository).
