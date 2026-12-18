import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

/-- One successful use either leaves the period alone and takes exactly `useAmount` from the
remaining allowance, or moves `lastReset` strictly forward. -/
theorem spendingLimitUse_step (sl s : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok s) :
    sl.lastReset ≤ s.lastReset ∧
      (s.lastReset = sl.lastReset → s.remainingAmount + useAmount = sl.remainingAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && now > sl.lastReset &&
      now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧ now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    have hp : 1 ≤ (now - sl.lastReset) / sl.periodSeconds :=
      (Nat.le_div_iff_mul_le hc.1).2 (by omega)
    have hm : sl.periodSeconds ≤ (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
      have := Nat.mul_le_mul_right sl.periodSeconds hp
      omega
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      refine ⟨by simp only; omega, fun he => ?_⟩
      simp only at he
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      refine ⟨by simp only; omega, fun _ => ?_⟩
      simp only
      omega

/-- The fold version: `lastReset` never moves back, and if it ends where it started, the uses
took exactly their total from the remaining allowance. -/
theorem spendingLimitUse_fold_step (uses : List (Nat × Nat)) :
    ∀ (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset →
          (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount) := by
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons u us ih =>
    intro sl sl' h
    simp only [List.foldlM_cons] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hs] at h
      cases h
    | ok s =>
      rw [hs] at h
      have h1 := spendingLimitUse_step sl s u.1 u.2 hs
      have h2 := ih s sl' h
      refine ⟨Nat.le_trans h1.1 h2.1, fun he => ?_⟩
      have hs1 : s.lastReset = sl.lastReset := by omega
      have hs2 : sl'.lastReset = s.lastReset := by omega
      have k1 := h1.2 hs1
      have k2 := h2.2 hs2
      simp only [List.map_cons, List.sum_cons]
      omega

end LeanMultisig.Model

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := (spendingLimitUse_fold_step uses sl sl' h).2 hsame
  omega
