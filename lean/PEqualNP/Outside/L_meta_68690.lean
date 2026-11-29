import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68690

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [7, 11]⟩,
  ⟨.and, [4, 12]⟩,
  ⟨.or, [6, 9]⟩,
  ⟨.or, [0, 3]⟩,
  ⟨.and, [14, 15]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.and, [17, 18]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.and, [20, 21]⟩,
  ⟨.or, [19, 22]⟩,
  ⟨.or, [2, 5]⟩,
  ⟨.or, [0, 24]⟩,
  ⟨.and, [10, 25]⟩,
  ⟨.or, [23, 26]⟩,
  ⟨.or, [16, 27]⟩,
  ⟨.or, [13, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_68690

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_meta_68690 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56409024793 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_68690.witness, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_68690.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt PEqualNP.Outside.L_meta_68690.witness
    decide +kernel
  · decide +kernel
  · decide +kernel

