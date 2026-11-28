import Mathlib

/-!
# Solutions of `x^y y^z = z^x` missing from Sun's list (MathOverflow 387042)

Stand-alone check, Lean v4.33.1 / Mathlib 0df444a.
* `sol_1875`, `sol_3375`, `sol_25600`, `sol_31104`: the four new solutions found by the search in `code/`.
* `family`: for every `u ≥ 3`, `(x, y, z) = (u z, (u - 2) z, z)` with `z = u^(u-2) (u - 2)` is a solution
  with `x ≠ z`; it contains `(9,3,3)`, `(128,64,32)`, `(1875,1125,375)`, `(31104,20736,5184)`.
* `not_conj1`: Sun's Conjecture 1 (exactly the statement of the Left to Solve problem `mo-387042`) is false.
-/

/-- `(3·5⁴, 3²·5³, 3·5³)`. -/
theorem sol_1875 : (1875 : ℕ) ^ 1125 * 1125 ^ 375 = 375 ^ 1875 := by
  have key : ∀ a b : ℕ, (a * b ^ 4) ^ 1125 * (a ^ 2 * b ^ 3) ^ 375 = (a * b ^ 3) ^ 1875 := by
    intro a b; ring
  simpa only [show (3 : ℕ) * 5 ^ 4 = 1875 by norm_num, show (3 : ℕ) ^ 2 * 5 ^ 3 = 1125 by norm_num,
    show (3 : ℕ) * 5 ^ 3 = 375 by norm_num] using key 3 5

/-- `(3³·5³, 3·5⁴, 3²·5³)`. -/
theorem sol_3375 : (3375 : ℕ) ^ 1875 * 1875 ^ 1125 = 1125 ^ 3375 := by
  have key : ∀ a b : ℕ, (a ^ 3 * b ^ 3) ^ 1875 * (a * b ^ 4) ^ 1125 = (a ^ 2 * b ^ 3) ^ 3375 := by
    intro a b; ring
  simpa only [show (3 : ℕ) ^ 3 * 5 ^ 3 = 3375 by norm_num, show (3 : ℕ) * 5 ^ 4 = 1875 by norm_num,
    show (3 : ℕ) ^ 2 * 5 ^ 3 = 1125 by norm_num] using key 3 5

/-- `(2¹⁰·5², 2⁷·5³, 2⁸·5²)`. -/
theorem sol_25600 : (25600 : ℕ) ^ 16000 * 16000 ^ 6400 = 6400 ^ 25600 := by
  have key : ∀ a b : ℕ, (a ^ 10 * b ^ 2) ^ 16000 * (a ^ 7 * b ^ 3) ^ 6400 = (a ^ 8 * b ^ 2) ^ 25600 := by
    intro a b; ring
  simpa only [show (2 : ℕ) ^ 10 * 5 ^ 2 = 25600 by norm_num, show (2 : ℕ) ^ 7 * 5 ^ 3 = 16000 by norm_num,
    show (2 : ℕ) ^ 8 * 5 ^ 2 = 6400 by norm_num] using key 2 5

/-- `(2⁷·3⁵, 2⁸·3⁴, 2⁶·3⁴)`. -/
theorem sol_31104 : (31104 : ℕ) ^ 20736 * 20736 ^ 5184 = 5184 ^ 31104 := by
  have key : ∀ a b : ℕ, (a ^ 7 * b ^ 5) ^ 20736 * (a ^ 8 * b ^ 4) ^ 5184 = (a ^ 6 * b ^ 4) ^ 31104 := by
    intro a b; ring
  simpa only [show (2 : ℕ) ^ 7 * 3 ^ 5 = 31104 by norm_num, show (2 : ℕ) ^ 8 * 3 ^ 4 = 20736 by norm_num,
    show (2 : ℕ) ^ 6 * 3 ^ 4 = 5184 by norm_num] using key 2 3

/-- The family `x = (k+2) z`, `y = k z`, `z = (k+2)^k k` (that is, `u = k + 2`). -/
theorem family (k : ℕ) :
    ((k + 2) * ((k + 2) ^ k * k)) ^ (k * ((k + 2) ^ k * k)) * (k * ((k + 2) ^ k * k)) ^ ((k + 2) ^ k * k) =
      ((k + 2) ^ k * k) ^ ((k + 2) * ((k + 2) ^ k * k)) := by
  set z := (k + 2) ^ k * k with hz
  calc ((k + 2) * z) ^ (k * z) * (k * z) ^ z
      = ((k + 2) ^ k * k) ^ z * z ^ (k * z + z) := by
        rw [mul_pow, mul_pow, mul_pow, pow_mul, pow_add]; ring
    _ = z ^ ((k + 2) * z) := by rw [← hz, ← pow_add]; congr 1; ring

/-- Sun's Conjecture 1, as in the Left to Solve statement `OMA.S_mo_387042.main`, is false. -/
theorem not_conj1 :
    ¬ ∀ x y z : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ z → x ^ y * y ^ z = z ^ x → x ≠ z →
      (x, y, z) ∈ ({(8, 2, 2), (9, 3, 3), (4, 2, 8), (16, 4, 32), (128, 64, 32), (512, 256, 32),
        (686, 392, 98)} : Finset (ℕ × ℕ × ℕ)) := by
  intro h
  have := h 1875 1125 375 (by norm_num) (by norm_num) (by norm_num) sol_1875 (by norm_num)
  simp at this

#print axioms sol_1875
#print axioms sol_3375
#print axioms sol_25600
#print axioms sol_31104
#print axioms family
#print axioms not_conj1
