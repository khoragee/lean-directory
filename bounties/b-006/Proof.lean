import ProtectedTransfer

open LeanSVM
open LeanSVM.CPI

namespace ProtectedTransfer.B006

open ProtectedTransfer
open ProtectedTransfer.Verify

theorem word_byte0 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 0).toUInt8 = b0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte1 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte2 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 16).toUInt8 = b2 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte3 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 24).toUInt8 = b3 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte4 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 32).toUInt8 = b4 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte5 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 40).toUInt8 = b5 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte6 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 48).toUInt8 = b6 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp

theorem word_byte7 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
      ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32))
      >>> 56).toUInt8 = b7 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat, UInt64.toBitVec_ofNat, BitVec.reduceMod,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, UInt64.toBitVec_shiftRight]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;> simp
theorem mem_byte0 (s : SvmState) (a : UInt64) :
    s.mem (a) = ((s.readU64 a) >>> 0).toUInt8 := by
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte0 _ _ _ _ _ _ _ _).symm

theorem mem_byte1 (s : SvmState) (a : UInt64) :
    s.mem (a + 1) = ((s.readU64 a) >>> 8).toUInt8 := by
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte1 _ _ _ _ _ _ _ _).symm

theorem mem_byte2 (s : SvmState) (a : UInt64) :
    s.mem (a + 2) = ((s.readU64 a) >>> 16).toUInt8 := by
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte2 _ _ _ _ _ _ _ _).symm

theorem mem_byte3 (s : SvmState) (a : UInt64) :
    s.mem (a + 3) = ((s.readU64 a) >>> 24).toUInt8 := by
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte3 _ _ _ _ _ _ _ _).symm

theorem mem_byte4 (s : SvmState) (a : UInt64) :
    s.mem (a + 4) = ((s.readU64 a) >>> 32).toUInt8 := by
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte4 _ _ _ _ _ _ _ _).symm

theorem mem_byte5 (s : SvmState) (a : UInt64) :
    s.mem (a + 5) = ((s.readU64 a) >>> 40).toUInt8 := by
  rw [show a + 5 = a + 4 + 1 by rw [UInt64.add_assoc]; rfl]
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte5 _ _ _ _ _ _ _ _).symm

theorem mem_byte6 (s : SvmState) (a : UInt64) :
    s.mem (a + 6) = ((s.readU64 a) >>> 48).toUInt8 := by
  rw [show a + 6 = a + 4 + 2 by rw [UInt64.add_assoc]; rfl]
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte6 _ _ _ _ _ _ _ _).symm

theorem mem_byte7 (s : SvmState) (a : UInt64) :
    s.mem (a + 7) = ((s.readU64 a) >>> 56).toUInt8 := by
  rw [show a + 7 = a + 4 + 3 by rw [UInt64.add_assoc]; rfl]
  unfold SvmState.readU64 SvmState.readU32
  exact (word_byte7 _ _ _ _ _ _ _ _).symm

theorem readU64_bytes (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) (i : UInt64)
    (hi : i < 8) : s.readU8 (a + i) = s.readU8 (b + i) := by
  have hn : i.toNat < 8 := by simpa [UInt64.lt_iff_toNat_lt] using hi
  unfold SvmState.readU8
  have c : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨
      i.toNat = 6 ∨ i.toNat = 7 := by omega
  rcases c with c|c|c|c|c|c|c|c
  · obtain rfl : i = 0 := UInt64.toNat_inj.mp (by simpa using c)
    simp only [UInt64.add_zero]
    rw [mem_byte0, mem_byte0, h]
  · obtain rfl : i = 1 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte1, mem_byte1, h]
  · obtain rfl : i = 2 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte2, mem_byte2, h]
  · obtain rfl : i = 3 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte3, mem_byte3, h]
  · obtain rfl : i = 4 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte4, mem_byte4, h]
  · obtain rfl : i = 5 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte5, mem_byte5, h]
  · obtain rfl : i = 6 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte6, mem_byte6, h]
  · obtain rfl : i = 7 := UInt64.toNat_inj.mp (by simpa using c)
    rw [mem_byte7, mem_byte7, h]

/-! Public copies of the private helpers of `ProtectedTransfer.Program`, identical in body, so that
    the handler can be unfolded here. `cancel'` is definitionally `cancel`. -/

def readUnixTime' : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

def credit' (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

def checkVault' (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount

def settle' (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool) :
    SolanaM Unit := do
  let now ← readUnixTime'
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, s) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  credit' toRecip r
  credit' toSender s

def cancel' (sender : AccountView) (progId : Ptr) (op : UInt8) : SolanaM Unit := do
  let vault ← AccountView.nextCursor sender
  AccountView.requireNonDup sender
  checkVault' vault progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  settle' vault sender sender op (isSender && signed)

theorem cancel_eq (sender : AccountView) (progId : Ptr) (op : UInt8) (s : SvmState) :
    cancel sender progId op s = cancel' sender progId op s := rfl

theorem rawLoadU8_ok {p : Ptr} {v : UInt8} {s s' : SvmState} (h : rawLoadU8 p s = .ok v s') :
    v = s.readU8 p ∧ s' = s := by
  simp only [rawLoadU8, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem rawLoadU64_ok {p : Ptr} {v : UInt64} {s s' : SvmState} (h : rawLoadU64 p s = .ok v s') :
    v = s.readU64 p ∧ s' = s := by
  simp only [rawLoadU64, SvmStep.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem nextCursor_ok {a v : Ptr} {s s' : SvmState} (h : AccountView.nextCursor a s = .ok v s') :
    s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  split at h2
  · obtain ⟨l, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨-, rfl⟩ := rawLoadU64_ok h3
    exact (pure_ok h4).2
  · exact (pure_ok h2).2

theorem requireNonDup_ok {a : Ptr} {e : UInt64} {u : Unit} {s s' : SvmState}
    (h : AccountView.requireNonDup a e s = .ok u s') : s' = s := by
  unfold AccountView.requireNonDup at h
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := rawLoadU8_ok h1
  exact (require_ok h2).2

theorem flag_ok {a : Ptr} {v : Bool} {s s' : SvmState}
    (h : (do let b ← rawLoadU8 a; return b != 0 : SolanaM Bool) s = .ok v s') :
    v = (s.readU8 a != 0) ∧ s' = s := by
  obtain ⟨d, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨he, rfl⟩ := pure_ok h2
  exact ⟨he.symm, rfl⟩

theorem pubkeyEq_ok {p1 p2 : Ptr} {v : Bool} {s s' : SvmState} (h : pubkeyEq p1 p2 s = .ok v s') :
    s' = s ∧ (v = true → s.readU64 p1 = s.readU64 p2 ∧ s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧ s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  obtain ⟨a0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h1
  obtain ⟨b0, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h3
  split at h4
  · obtain ⟨rfl, rfl⟩ := pure_ok h4
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  rename_i c0
  obtain ⟨a1, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h5
  obtain ⟨b1, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h7
  split at h8
  · obtain ⟨rfl, rfl⟩ := pure_ok h8
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  rename_i c1
  obtain ⟨a2, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h9
  obtain ⟨b2, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h11
  split at h12
  · obtain ⟨rfl, rfl⟩ := pure_ok h12
    exact ⟨rfl, fun h => absurd h (by decide)⟩
  rename_i c2
  obtain ⟨a3, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h13
  obtain ⟨b3, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨rfl, rfl⟩ := rawLoadU64_ok h15
  obtain ⟨rfl, rfl⟩ := pure_ok h16
  refine ⟨rfl, fun hv => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using c0
  · simpa using c1
  · simpa using c2
  · simpa using hv

theorem checkVault'_ok {v p : Ptr} {u : Unit} {s s' : SvmState} (h : checkVault' v p s = .ok u s') :
    s' = s := by
  unfold checkVault' at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have e1 := requireNonDup_ok h1; subst e1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨-, e2⟩ := flag_ok h3; subst e2
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  obtain ⟨-, e3⟩ := require_ok h5; subst e3
  obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨e4, -⟩ := pubkeyEq_ok h7; subst e4
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  obtain ⟨-, e5⟩ := require_ok h9; subst e5
  obtain ⟨_, s6, h11, h12⟩ := bind_ok h10
  obtain ⟨-, e6⟩ := rawLoadU64_ok h11; subst e6
  obtain ⟨_, s7, h13, h14⟩ := bind_ok h12
  obtain ⟨-, e7⟩ := require_ok h13; subst e7
  obtain ⟨_, s8, h15, h16⟩ := bind_ok h14
  obtain ⟨-, e8⟩ := rawLoadU64_ok h15; subst e8
  exact (require_ok h16).2

theorem settle'_ok {v a b : Ptr} {op : UInt8} {ok : Bool} {u : Unit} {s s' : SvmState}
    (hop : op = opCancel ∨ op = opReclaim) (h : settle' v a b op ok s = .ok u s') : ok = true := by
  unfold settle' at h
  obtain ⟨_, s1, _, h2⟩ := bind_ok h
  obtain ⟨_, s2, _, h4⟩ := bind_ok h2
  obtain ⟨_, s3, _, h6⟩ := bind_ok h4
  obtain ⟨_, s4, _, h8⟩ := bind_ok h6
  obtain ⟨p, s5, h9, _⟩ := bind_ok h8
  rcases hop with rfl | rfl
  · exact (cancel_requires_sender h9).1
  · exact (reclaim_requires_sender_and_delay h9).1

theorem bytes32 (s : SvmState) (p1 p2 : UInt64) (w0 : s.readU64 p1 = s.readU64 p2)
    (w1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8)) (w2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16))
    (w3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) (k : UInt64) (hk : k < 32) :
    s.readU8 (p1 + k) = s.readU8 (p2 + k) := by
  have hn : k.toNat < 32 := by simpa [UInt64.lt_iff_toNat_lt] using hk
  have hq : k.toNat < 8 ∨ (8 ≤ k.toNat ∧ k.toNat < 16) ∨ (16 ≤ k.toNat ∧ k.toNat < 24) ∨
      24 ≤ k.toNat := by omega
  rcases hq with hq | hq | hq | hq
  · exact readU64_bytes s p1 p2 w0 k (by simpa [UInt64.lt_iff_toNat_lt] using hq)
  · have e : k = 8 + (k - 8) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq.1)]
      simp
      omega
    have hr : k - 8 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq.1)]
      simp
      omega
    rw [e, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact readU64_bytes s (p1 + 8) (p2 + 8) w1 (k - 8) hr
  · have e : k = 16 + (k - 16) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq.1)]
      simp
      omega
    have hr : k - 16 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq.1)]
      simp
      omega
    rw [e, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact readU64_bytes s (p1 + 16) (p2 + 16) w2 (k - 16) hr
  · have e : k = 24 + (k - 24) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq)]
      simp
      omega
    have hr : k - 24 < 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by simpa [UInt64.le_iff_toNat_le] using hq)]
      simp
      omega
    rw [e, ← UInt64.add_assoc, ← UInt64.add_assoc]
    exact readU64_bytes s (p1 + 24) (p2 + 24) w3 (k - 24) hr

end ProtectedTransfer.B006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  rw [B006.cancel_eq] at h
  unfold B006.cancel' at h
  obtain ⟨vault, s1, h1, h2⟩ := Verify.bind_ok h
  have e1 := B006.nextCursor_ok h1; subst e1
  obtain ⟨_, s2, h3, h4⟩ := Verify.bind_ok h2
  have e2 := B006.requireNonDup_ok h3; subst e2
  obtain ⟨_, s3, h5, h6⟩ := Verify.bind_ok h4
  have e3 := B006.checkVault'_ok h5; subst e3
  obtain ⟨_, s4, h7, h8⟩ := Verify.bind_ok h6
  obtain ⟨-, e4⟩ := B006.flag_ok h7; subst e4
  obtain ⟨_, s5, h9, h10⟩ := Verify.bind_ok h8
  obtain ⟨-, e5⟩ := Verify.require_ok h9; subst e5
  obtain ⟨isS, s6, h11, h12⟩ := Verify.bind_ok h10
  obtain ⟨e6, hw⟩ := B006.pubkeyEq_ok h11; subst e6
  obtain ⟨sg, s7, h13, h14⟩ := Verify.bind_ok h12
  obtain ⟨hsg, e7⟩ := B006.flag_ok h13; subst e7
  have hok := B006.settle'_ok hop h14
  rw [Bool.and_eq_true] at hok
  obtain ⟨hS, hG⟩ := hok
  refine ⟨?_, vault, h1, ?_⟩
  · subst hsg
    simpa using hG
  · obtain ⟨w0, w1, w2, w3⟩ := hw hS
    exact B006.bytes32 _ _ _ w0 w1 w2 w3
