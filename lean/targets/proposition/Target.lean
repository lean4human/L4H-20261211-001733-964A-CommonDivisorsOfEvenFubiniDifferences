import Mathlib

def wishpool_target_prop : Prop :=
  let a : ℕ → ℤ := fun n =>
    Finset.sum (Finset.range (2 * n + 1)) fun k =>
      (Nat.factorial k : ℤ) * (Nat.stirlingSecond (2 * n) k : ℤ)
  ∀ m : ℕ, 0 < m →
    ((∀ n : ℕ, 1 < n → (m : ℤ) ∣ (a (n + 1) - a n)) ↔ m ∣ 288)
