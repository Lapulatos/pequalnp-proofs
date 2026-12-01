import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115519_aux

def table : ℕ := 18446744073709551360 * 2 ^ 64 + 18373560579764781056

def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    { op := .and, inputs := [0, 3] },
    { op := .or, inputs := [1, 2] },
    { op := .or, inputs := [7, 8] },
    { op := .and, inputs := [4, 5] },
    { op := .and, inputs := [9, 10] },
    { op := .or, inputs := [3, 4] },
    { op := .or, inputs := [5, 12] },
    { op := .and, inputs := [6, 13] },
    { op := .or, inputs := [11, 14] }
  ]
  output := 15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma upper9 : PEqualNP.MetaComplexity.HasCircuitSize 7
    (fun x : Fin 7 → Bool => Nat.testBit table
      (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide
  · decide

end PEqualNP.Outside.L_meta_115519_aux

theorem PEqualNP.Outside.L_meta_115519 :
    PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool => PEqualNP.Outside.L_meta_115519_aux.table.testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact PEqualNP.Outside.L_meta_115519_aux.upper9
