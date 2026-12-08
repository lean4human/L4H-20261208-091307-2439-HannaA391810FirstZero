import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.NumberTheory.PrimeCounting

open scoped BigOperators

/-- The coefficient of x^(-k) in Hanna's bilateral Laurent series, expanded at zero.
For n > 0 only finitely many outer indices contribute to this coefficient. -/
noncomputable def HannaA391810.T (n k : ℕ) : ℚ :=
  let monomial (j : ℤ) : LaurentSeries ℚ := HahnSeries.single j 1
  ∑ᶠ j : ℤ, (monomial j * (1 - monomial j) ^ ((n : ℤ) + j)).coeff (-(k : ℤ))

/-- The last column of row n, with the coefficient of x^0 at column zero. -/
def HannaA391810.rowBound (n : ℕ) : ℕ := ((n + 1) / 2)^2

/-- The least prime strictly greater than n. Mathlib numbers primes from zero. -/
noncomputable def HannaA391810.nextPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.primeCounting n)

/-- A391810 (C.11), second clause. The next prime after n is the first zero in row n. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    let q := HannaA391810.nextPrime n
    q ≤ HannaA391810.rowBound n ∧
      HannaA391810.T n q = 0 ∧
      ∀ k : ℕ, k < q → HannaA391810.T n k ≠ 0
