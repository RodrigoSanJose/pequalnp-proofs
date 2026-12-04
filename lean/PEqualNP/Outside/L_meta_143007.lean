import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_143007

private theorem tableIndex_succ143007 {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem tableIndex_lt143007 : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [tableIndex_succ143007, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

private theorem testBit_tableIndex143007 : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := tableIndex_lt143007 (fun i : Fin n => x i.castSucc)
    rw [tableIndex_succ143007]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

private theorem tableBit143007 : ∀ j : Fin 64,
    (18373840942294433020 : ℕ).testBit j =
      (((j.val.testBit 3 && j.val.testBit 0) && j.val.testBit 5) ||
        j.val.testBit 1 || j.val.testBit 2) := by decide +kernel

end PEqualNP.Outside.L_meta_143007

open PEqualNP.Outside.L_meta_143007 in
theorem PEqualNP.Outside.L_meta_143007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373840942294433020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 2]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    have h := (tableBit143007 ⟨tableIndex x, tableIndex_lt143007 x⟩).symm
    calc
      _ = (((x 3 && x 0) && x 5) || x 1 || x 2) := by
        simp [Circuit.eval, Circuit.wires, GateOp.eval, List.ofFn_succ]
      _ = _ := by
        let row := tableIndex x
        have bit (i : ℕ) (hi : i < 6) : row.testBit i = x ⟨i, hi⟩ :=
          testBit_tableIndex143007 x ⟨i, hi⟩
        change (((row.testBit 3 && row.testBit 0) && row.testBit 5) ||
          row.testBit 1 || row.testBit 2) = _ at h
        rw [bit 3 (by decide), bit 0 (by decide), bit 5 (by decide),
          bit 1 (by decide), bit 2 (by decide)] at h
        exact h
