module
public import R39FiveShapes
@[expose] public section


namespace R39FiveShapes

def pack : List Nat → Nat
  | [] => 0
  | a::as => (2^a) ||| pack as

theorem pack_test (L : List Nat) (i : Nat) : (pack L).testBit i = decide (i∈L) := by
  induction L with
  | nil => simp [pack]
  | cons a L ih => simp [pack,Nat.testBit_two_pow,ih,eq_comm]

def bitIndices (f : Fin 10 → Bool) := (List.finRange 10).filter f

def encode (f : Fin 10 → Bool) : Fin 1024 :=
  ⟨pack ((bitIndices f).map Fin.val), by
    apply Nat.lt_pow_two_of_testBit (n := 10)
    intro i hi
    rw [pack_test]
    apply decide_eq_false
    intro H
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp H
    exact (Nat.not_lt_of_ge hi) j.isLt⟩

theorem encode_test (f : Fin 10 → Bool) (k : Fin 10) : (encode f).val.testBit k.val=f k := by
  change (pack ((bitIndices f).map Fin.val)).testBit k.val=f k
  rw [pack_test]
  have H : k.val∈List.map Fin.val (bitIndices f) ↔ f k=true := by
    constructor
    · intro H
      obtain ⟨j,hj,he⟩ := List.mem_map.mp H
      have heq : j=k := Fin.ext he
      subst j
      exact (List.mem_filter.mp hj).2
    · intro H
      exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨by simp,H⟩,rfl⟩
  cases hk : f k <;> simp [H,hk]

#print axioms encode_test
end R39FiveShapes
