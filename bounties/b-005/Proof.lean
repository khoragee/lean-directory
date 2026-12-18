import Postbasis.Policy

namespace Postbasis.Policy

theorem ite_ne_zero {c : Prop} [Decidable c] {x y : UInt64} (hx : x ≠ 0) (hy : y ≠ 0) :
    (if c then x else y) ≠ 0 := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx
  · rw [ite_eq_right h]; exact hy

/-- A check that passes for a withdrawal (op 1) had the amount within the balance. -/
theorem check_withdraw_le (s : State) (a : Action) (f : Facts) (hc : check s a f = 0)
    (hop : a.op = 1) : a.amount ≤ s.balance := by
  apply Classical.byContradiction
  intro hgt
  have hgt' : (a.amount == 0 || decide (a.amount > s.balance)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine Or.inr ?_
    show s.balance < a.amount
    rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at hgt; omega
  have e1 : (decide ((1 : UInt64) < 1) || decide ((1 : UInt64) > 6)) = false := by decide
  have e2 : ((1 : UInt64) == 6) = false := by decide
  have e3 : ((1 : UInt64) == 1) = true := by decide
  unfold check checkAuthorized at hc
  simp only [hop, hgt', e1, e2, e3, Bool.false_eq_true, ↓reduceIte] at hc
  revert hc
  repeat' apply ite_ne_zero
  all_goals decide

/-- While a recovery is pending, only a cancel (op 4) or a completion (op 6) passes the check. -/
theorem check_pending_op (s : State) (a : Action) (f : Facts) (hp : s.pending = 1)
    (hc : check s a f = 0) : a.op = 4 ∨ a.op = 6 := by
  apply Classical.byContradiction
  intro hne
  have h6 : (a.op == 6) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hne (Or.inr h)
  have h4 : (s.pending == 1 && a.op != 4) = true := by
    simp only [hp, Bool.and_eq_true, beq_self_eq_true, bne_iff_ne, ne_eq, true_and]
    exact fun h => hne (Or.inl h)
  unfold check checkAuthorized at hc
  simp only [h6, h4, Bool.false_eq_true, ↓reduceIte] at hc
  revert hc
  repeat' apply ite_ne_zero
  all_goals decide

theorem step_of_check_eq_zero (t : State) (a : Action) (f : Facts) (hc : check t a f = 0) :
    step t a f = commit t a := by
  unfold step
  simp only [hc, beq_self_eq_true, ↓reduceIte]

theorem step_of_check_ne_zero (t : State) (a : Action) (f : Facts) (hc : check t a f ≠ 0) :
    step t a f = { code := check t a f, effect := 0, state := t } := by
  have h : (check t a f == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hc
  unfold step
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem check_of_step_code (t : State) (a : Action) (f : Facts) (h : (step t a f).code = 0) :
    check t a f = 0 := by
  apply Classical.byContradiction
  intro hc
  rw [step_of_check_ne_zero t a f hc] at h
  exact hc h

/-- One step: the balance after it plus what it paid out is the balance before it. -/
theorem step_balance_accounted (t : State) (a : Action) (f : Facts) :
    (step t a f).state.balance.toNat +
        (if (step t a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = t.balance.toNat := by
  by_cases hc : check t a f = 0
  · rw [step_of_check_eq_zero t a f hc]
    by_cases hop : a.op = 1
    · have hle := check_withdraw_le t a f hc hop
      have hb : (commit t a).state.balance = t.balance - a.amount := by
        simp only [commit, hop, beq_self_eq_true, ↓reduceIte]
      have hcode : (commit t a).code = 0 := rfl
      rw [hb, hcode, UInt64.toNat_sub_of_le _ _ hle]
      simp only [hop, and_self, ↓reduceIte]
      rw [UInt64.le_iff_toNat_le] at hle
      omega
    · have hb : (commit t a).state.balance = t.balance := by
        have : (a.op == 1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hop
        simp only [commit, this, Bool.false_eq_true, ↓reduceIte]
      rw [hb]
      simp only [hop, and_false, ↓reduceIte, Nat.add_zero]
  · rw [step_of_check_ne_zero t a f hc]
    simp only [hc, false_and, ↓reduceIte, Nat.add_zero]

theorem fold_balance_accounted (tr : List (Action × Facts)) :
    ∀ acc : State × Nat,
      (tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).1.balance.toNat +
      (tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).2 =
      acc.1.balance.toNat + acc.2 := by
  induction tr with
  | nil => intro acc; rfl
  | cons af tr ih =>
    intro acc
    rw [List.foldl_cons, ih]
    have := step_balance_accounted acc.1 af.1 af.2
    dsimp only
    omega

end Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  intro r
  refine ⟨?_, fun t a f hp hc => check_pending_op t a f hp (check_of_step_code t a f hc)⟩
  have := fold_balance_accounted tr (s, 0)
  exact this
