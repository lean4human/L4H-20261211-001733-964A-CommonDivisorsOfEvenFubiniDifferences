import Target

open scoped BigOperators

private def fubini (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 * n + 1), (k.factorial : ℤ) * (Nat.stirlingSecond (2 * n) k : ℤ)

private def state (t : ℕ) (k : Fin 8) : ZMod 288 :=
  ((k.val.factorial * Nat.stirlingSecond t k.val : ℕ) : ZMod 288)

private def step (v : Fin 8 → ZMod 288) (k : Fin 8) : ZMod 288 :=
  (k.val : ZMod 288) * (v k + if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0)

private theorem state_step (t : ℕ) : state (t + 1) = step (state t) := by
  funext k
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => simp [state, step, Nat.stirlingSecond_succ_zero]
  | succ k =>
    unfold state step
    simp only [Nat.succ_pos', dite_eq_left, Nat.succ_sub_one, Nat.stirlingSecond_succ_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    ring

private theorem state_two_steps (n : ℕ) : state (2 * (n + 1)) = step (step (state (2 * n))) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, state_step, state_step]

-- Twelve successive even-index states from index three, reduced modulo 288.
private def table : Fin 12 → Fin 8 → ZMod 288 :=
  ![![0, 1, 62, 252, 120, 72, 144, 0],
    ![0, 1, 254, 36, 216, 144, 0, 0],
    ![0, 1, 158, 108, 24, 216, 144, 0],
    ![0, 1, 62, 180, 120, 0, 0, 0],
    ![0, 1, 254, 252, 216, 72, 144, 0],
    ![0, 1, 158, 36, 24, 144, 0, 0],
    ![0, 1, 62, 108, 120, 216, 144, 0],
    ![0, 1, 254, 180, 216, 0, 0, 0],
    ![0, 1, 158, 252, 24, 72, 144, 0],
    ![0, 1, 62, 36, 120, 144, 0, 0],
    ![0, 1, 254, 108, 216, 216, 144, 0],
    ![0, 1, 158, 180, 24, 0, 0, 0]]

private theorem table_step (r : Fin 12) :
    step (step (table r)) = table (r + 1) := by
  funext k
  fin_cases r <;> fin_cases k <;> decide

private theorem state_periodic (n : ℕ) : state (2 * (n + 3)) = table (Fin.ofNat 12 n) := by
  induction n with
  | zero => funext k; fin_cases k <;> decide
  | succ n ih =>
    rw [show n + 1 + 3 = n + 3 + 1 by omega, state_two_steps, ih, table_step]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.ofNat]
    omega

private theorem truncated (n : ℕ) : (fubini n : ZMod 288) = ∑ k : Fin 8, state (2 * n) k := by
  unfold state
  rw [fubini, Int.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ((k.factorial * Nat.stirlingSecond (2 * n) k : ℕ) : ZMod 288)) 8]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  let t := 2 * n
  have h₁ : Finset.range (t + 1) ⊆ Finset.range (max (t + 1) 8) :=
    Finset.range_mono (le_max_left _ _)
  have h₂ : Finset.range 8 ⊆ Finset.range (max (t + 1) 8) :=
    Finset.range_mono (le_max_right _ _)
  trans ∑ k ∈ Finset.range (max (t + 1) 8),
    (k.factorial : ZMod 288) * (Nat.stirlingSecond t k : ZMod 288)
  · apply Finset.sum_subset h₁
    intro k _ hk
    have h : t < k := by simp at hk; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
  · symm
    apply Finset.sum_subset h₂
    intro k _ hk
    have h : 8 ≤ k := by simpa using hk
    have hd : 288 ∣ k.factorial :=
      (show 288 ∣ (8 : ℕ).factorial by decide).trans (Nat.factorial_dvd_factorial h)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]

private theorem fubini_residue (n : ℕ) (hn : 2 ≤ n) : (fubini n : ZMod 288) = 75 := by
  by_cases h : n = 2
  · subst n; decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [truncated, state_periodic]
  generalize (Fin.ofNat 12 m) = r
  fin_cases r <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  change (∀ n : ℕ, 1 < n → (m : ℤ) ∣ fubini (n + 1) - fubini n) ↔ m ∣ 288
  constructor
  · intro h
    have h₂ : (m : ℤ) ∣ 4608 := by convert h 2 (by decide) using 1; decide
    have h₃ : (m : ℤ) ∣ 541152 := by convert h 3 (by decide) using 1; decide
    have hcomb := dvd_sub (dvd_mul_of_dvd_left h₃ (7 : ℤ))
      (dvd_mul_of_dvd_left h₂ (822 : ℤ))
    have h288 : (m : ℤ) ∣ 288 := by convert hcomb using 1; decide
    exact_mod_cast h288
  · intro hd n hn
    have hd' : (m : ℤ) ∣ 288 := by exact_mod_cast hd
    apply hd'.trans
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, fubini_residue (n + 1) (by omega), fubini_residue n (by omega), sub_self]
