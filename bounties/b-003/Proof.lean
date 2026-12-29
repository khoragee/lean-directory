import LeanBunker.Model.Trace

namespace LeanBunker.Model.B003

open LeanBunker.Model

variable {T : Sorts}

/-- Every set approval bit belongs to a finalized bunker and is backed by a signature that the
    oracle accepts for that slot's current key, the current nonce and the pending hash. -/
def ApprovalsBacked (o : Oracle T) (s : State T) : Prop :=
  ∀ j : Slot, s.approvals j = true →
    s.finalized = true ∧ ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true

theorem approvalsBacked_step (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : ApprovalsBacked o s) (h : step o s i = .ok s') : ApprovalsBacked o s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hnf, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    intro j hj
    have h1 := (hs j hj).1
    rw [hnf] at h1
    cases h1
  | finalize c sg =>
    obtain ⟨-, -, hnf, -, -, rfl⟩ := step_finalize_ok h
    intro j hj
    have h1 := (hs j hj).1
    rw [hnf] at h1
    cases h1
  | propose hash idx σ =>
    obtain ⟨hf, hi, -, -, hv, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · intro j hj
      refine ⟨hf, ?_⟩
      by_cases hji : j = ⟨idx, hi⟩
      · subst hji
        exact ⟨σ, by rw [hph]; exact hv⟩
      · have hj' : s.approvals j = true := by simpa [setBit, hji] using hj
        exact (hs j hj').2
    · intro j hj
      have hji : j = ⟨idx, hi⟩ := by simpa [onlyBit] using hj
      subst hji
      exact ⟨hf, σ, hv⟩
  | approve idx σ =>
    obtain ⟨hf, -, hi, -, -, -, hv, rfl⟩ := step_approve_ok h
    intro j hj
    by_cases hji : j = ⟨idx, hi⟩
    · subst hji
      exact ⟨hf, σ, hv⟩
    · have hj' : s.approvals j = true := by simpa [setBit, hji] using hj
      exact hs j hj'
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    intro j hj
    simp [noBits] at hj

theorem approvalsBacked_reachable (o : Oracle T) (s : State T) (hr : Reachable o s) :
    ApprovalsBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hinit, rfl⟩ := hr
  apply runs_preserves (ApprovalsBacked o) o (approvalsBacked_step o) tr s0
  unfold init at hinit
  split at hinit
  · cases hinit
    intro j hj
    simp [noBits] at hj
  · cases hinit

end LeanBunker.Model.B003

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  have hinv := B003.approvalsBacked_reachable o s hr
  obtain ⟨-, -, hq, hsha, -, -⟩ := step_execute_ok h
  refine ⟨allSlots.filter (fun j => s.approvals j && s.present j && decide (j.val < s.keyCount)),
    allSlots_nodup.filter _, hq, ?_⟩
  intro i hi
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨-, ⟨ha, hpr⟩, hlt⟩ := hi
  obtain ⟨-, σ, hσ⟩ := hinv i ha
  exact ⟨hpr, hlt, σ, by rw [hsha]; exact hσ⟩
