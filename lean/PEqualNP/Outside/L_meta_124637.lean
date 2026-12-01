import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124637

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.and, [0, 7]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.and, [11, 12]⟩,
  ⟨.or, [10, 13]⟩,
  ⟨.and, [1, 8]⟩,
  ⟨.or, [6, 15]⟩,
  ⟨.or, [2, 16]⟩,
  ⟨.or, [6, 9]⟩,
  ⟨.and, [2, 18]⟩,
  ⟨.or, [3, 19]⟩,
  ⟨.not, [20]⟩,
  ⟨.and, [17, 21]⟩,
  ⟨.or, [14, 22]⟩], 23⟩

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
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v0, v7]
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v4]
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v9]
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v11, v12]
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v10, v13]
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v1, v8]
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v15]
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v2, v16]
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v9]
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v18]
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v19]
  let v21 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v20]
  let v22 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v17, v21]
  let v23 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v14, v22]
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
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v0, v7]
  have h10 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] ⟨.and, [0, 7]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v4]
  have h11 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] ⟨.or, [3, 4]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := rfl
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v9]
  have h12 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ⟨.or, [5, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] := rfl
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v11, v12]
  have h13 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] ⟨.and, [11, 12]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] := rfl
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v10, v13]
  have h14 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] ⟨.or, [10, 13]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] := rfl
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v1, v8]
  have h15 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] ⟨.and, [1, 8]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := rfl
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v15]
  have h16 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ⟨.or, [6, 15]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := rfl
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v2, v16]
  have h17 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] ⟨.or, [2, 16]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] := rfl
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v9]
  have h18 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] ⟨.or, [6, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] := rfl
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v18]
  have h19 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] ⟨.and, [2, 18]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := rfl
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v19]
  have h20 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] ⟨.or, [3, 19]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] := rfl
  let v21 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v20]
  have h21 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] ⟨.not, [20]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21] := rfl
  let v22 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v17, v21]
  have h22 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21] ⟨.and, [17, 21]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22] := rfl
  let v23 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v14, v22]
  have h23 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22] ⟨.or, [14, 22]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23] := rfl
  change (List.foldl step (PEqualNP.Represents.oneEach i j) circuit.gates).getD 23 false = _
  simp only [ih, circuit, List.foldl_cons, List.foldl_nil, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23] <;> rfl

theorem rows : ∀ i j : Fin 5, rowValue i j = Nat.testBit 20493638 (5 * i.val + j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_124637

theorem PEqualNP.Outside.L_meta_124637 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493638 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_124637.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · intro i j
    exact (PEqualNP.Outside.L_meta_124637.trace i j).trans (PEqualNP.Outside.L_meta_124637.rows i j)
