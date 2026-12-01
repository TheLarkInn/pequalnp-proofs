import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124663

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [7, 9]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [0, 11]⟩,
  ⟨.or, [6, 9]⟩,
  ⟨.not, [13]⟩,
  ⟨.and, [1, 14]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.and, [2, 17]⟩,
  ⟨.or, [16, 18]⟩,
  ⟨.and, [3, 13]⟩,
  ⟨.or, [19, 20]⟩,
  ⟨.and, [4, 10]⟩,
  ⟨.or, [21, 22]⟩], 23⟩

def rowValue (i j : Fin 5) : Bool :=
  let v0 := decide ((0 : Fin 5) = i)
  let v1 := decide ((1 : Fin 5) = i)
  let v2 := decide ((2 : Fin 5) = i)
  let v3 := decide ((3 : Fin 5) = i)
  let v4 := decide ((4 : Fin 5) = i)
  let v5 := decide ((0 : Fin 5) = j)
  let v6 := decide ((1 : Fin 5) = j)
  let v7 := decide ((2 : Fin 5) = j)
  let v8 := decide ((3 : Fin 5) = j)
  let v9 := decide ((4 : Fin 5) = j)
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v7, v9]
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v10]
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v0, v11]
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v9]
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v13]
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v1, v14]
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v12, v15]
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v9]
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v17]
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v16, v18]
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v3, v13]
  let v21 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v19, v20]
  let v22 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v4, v10]
  let v23 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v21, v22]
  v23

def step (ws : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun k => ws.getD k false)]

theorem trace (i j : Fin 5) : circuit.eval (PEqualNP.Represents.oneEach i j) = rowValue i j := by
  let v0 := decide ((0 : Fin 5) = i)
  let v1 := decide ((1 : Fin 5) = i)
  let v2 := decide ((2 : Fin 5) = i)
  let v3 := decide ((3 : Fin 5) = i)
  let v4 := decide ((4 : Fin 5) = i)
  let v5 := decide ((0 : Fin 5) = j)
  let v6 := decide ((1 : Fin 5) = j)
  let v7 := decide ((2 : Fin 5) = j)
  let v8 := decide ((3 : Fin 5) = j)
  let v9 := decide ((4 : Fin 5) = j)
  have ih : PEqualNP.Represents.oneEach i j = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := rfl
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v7, v9]
  have h10 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] ⟨.or, [7, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v10]
  have h11 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] ⟨.not, [10]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := rfl
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v0, v11]
  have h12 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ⟨.and, [0, 11]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] := rfl
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v9]
  have h13 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] ⟨.or, [6, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] := rfl
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v13]
  have h14 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] ⟨.not, [13]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] := rfl
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v1, v14]
  have h15 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] ⟨.and, [1, 14]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := rfl
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v12, v15]
  have h16 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ⟨.or, [12, 15]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := rfl
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v9]
  have h17 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] ⟨.or, [5, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] := rfl
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v17]
  have h18 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] ⟨.and, [2, 17]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] := rfl
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v16, v18]
  have h19 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] ⟨.or, [16, 18]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := rfl
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v3, v13]
  have h20 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] ⟨.and, [3, 13]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] := rfl
  let v21 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v19, v20]
  have h21 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] ⟨.or, [19, 20]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21] := rfl
  let v22 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v4, v10]
  have h22 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21] ⟨.and, [4, 10]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22] := rfl
  let v23 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v21, v22]
  have h23 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22] ⟨.or, [21, 22]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23] := rfl
  change (List.foldl step (PEqualNP.Represents.oneEach i j) circuit.gates).getD 23 false = _
  simp only [ih, circuit, List.foldl_cons, List.foldl_nil, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> rfl

theorem rows : ∀ i j : Fin 5, rowValue i j = Nat.testBit 21579179 (5 * i.val + j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_124663

theorem PEqualNP.Outside.L_meta_124663 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579179 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_124663.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · intro i j
    exact (PEqualNP.Outside.L_meta_124663.trace i j).trans (PEqualNP.Outside.L_meta_124663.rows i j)
