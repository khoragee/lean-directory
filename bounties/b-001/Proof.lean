import TokenSwap

namespace TokenSwap

/-- The algebra behind both liquidity cases: if `a·(S+L) ≤ a'·S` and `b·(S+L) ≤ b'·S`, then
`a·b·(S+L)² ≤ a'·b'·S²`. -/
theorem lpShare_mul_le (a b a' b' S S' : Nat) (hA : a * S' ≤ a' * S) (hB : b * S' ≤ b' * S) :
    a * b * S' ^ 2 ≤ a' * b' * S ^ 2 := by
  have h := Nat.mul_le_mul hA hB
  have e1 : a * b * S' ^ 2 = a * S' * (b * S') := by
    rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have e2 : a' * b' * S ^ 2 = a' * S * (b' * S) := by
    rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [e1, e2]; exact h

/-- A deposit of `x` and `y` that mints `L ≤ min (x·S/a) (y·S/b)` LP tokens. -/
theorem deposit_share_le (vA vB oA oB lp x y : Nat) (hA : oA ≤ vA) (hB : oB ≤ vB)
    (ha : 0 < vA - oA) (hb : 0 < vB - oB) :
    (vA - oA) * (vB - oB) *
        (lp + min (x * (lp + MINIMUM_LIQUIDITY) / (vA - oA))
          (y * (lp + MINIMUM_LIQUIDITY) / (vB - oB)) + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA + x - oA) * (vB + y - oB) * (lp + MINIMUM_LIQUIDITY) ^ 2 := by
  generalize hS : lp + MINIMUM_LIQUIDITY = S
  have hS' : ∀ L, lp + L + MINIMUM_LIQUIDITY = S + L := by intro L; omega
  rw [hS']
  generalize hL : min (x * S / (vA - oA)) (y * S / (vB - oB)) = L
  have hLA : L * (vA - oA) ≤ x * S :=
    (Nat.le_div_iff_mul_le ha).1 (hL ▸ Nat.min_le_left _ _)
  have hLB : L * (vB - oB) ≤ y * S :=
    (Nat.le_div_iff_mul_le hb).1 (hL ▸ Nat.min_le_right _ _)
  have eA : vA + x - oA = (vA - oA) + x := by omega
  have eB : vB + y - oB = (vB - oB) + y := by omega
  rw [eA, eB]
  generalize vA - oA = a at *
  generalize vB - oB = b at *
  apply lpShare_mul_le
  · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm a L]; omega
  · rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm b L]; omega

/-- A withdrawal that burns `w ≤ lp` LP tokens and pays `w·a/S` and `w·b/S`. -/
theorem withdraw_share_le (vA vB oA oB lp w : Nat) (_hA : oA ≤ vA) (_hB : oB ≤ vB)
    (hw : w ≤ lp) :
    (vA - oA) * (vB - oB) * (lp - w + MINIMUM_LIQUIDITY) ^ 2 ≤
      (vA - w * (vA - oA) / (lp + MINIMUM_LIQUIDITY) - oA) *
        (vB - w * (vB - oB) / (lp + MINIMUM_LIQUIDITY) - oB) * (lp + MINIMUM_LIQUIDITY) ^ 2 := by
  have hS : lp - w + MINIMUM_LIQUIDITY = (lp + MINIMUM_LIQUIDITY) - w := by omega
  rw [hS]
  have hpos : 0 < lp + MINIMUM_LIQUIDITY := by unfold MINIMUM_LIQUIDITY; omega
  have hwS : w ≤ lp + MINIMUM_LIQUIDITY := by omega
  generalize lp + MINIMUM_LIQUIDITY = S at *
  have kA : w * (vA - oA) / S * S ≤ w * (vA - oA) := Nat.div_mul_le_self _ _
  have kB : w * (vB - oB) / S * S ≤ w * (vB - oB) := Nat.div_mul_le_self _ _
  have lA : w * (vA - oA) / S ≤ vA - oA := by
    apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul_right _ hwS
  have lB : w * (vB - oB) / S ≤ vB - oB := by
    apply Nat.div_le_of_le_mul; exact Nat.mul_le_mul_right _ hwS
  have eA : vA - w * (vA - oA) / S - oA = (vA - oA) - w * (vA - oA) / S := by omega
  have eB : vB - w * (vB - oB) / S - oB = (vB - oB) - w * (vB - oB) / S := by omega
  rw [eA, eB]
  generalize vA - oA = a at *
  generalize vB - oB = b at *
  generalize w * a / S = outA at *
  generalize w * b / S = outB at *
  apply lpShare_mul_le
  · rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm a w]; omega
  · rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm b w]; omega

end TokenSwap

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply deposit_share_le <;> omega
  | withdraw w w' amount minimumAOut minimumBOut h =>
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply withdraw_share_le <;> omega
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
      not_true_eq_false, ↓reduceIte] at h <;> ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB] at *
      apply Nat.mul_le_mul_right
      assumption
  | claim w w' h =>
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure, Pool.effectiveA, Pool.effectiveB]
    all_goals
      obtain ⟨rfl, -⟩ := h
      simp

