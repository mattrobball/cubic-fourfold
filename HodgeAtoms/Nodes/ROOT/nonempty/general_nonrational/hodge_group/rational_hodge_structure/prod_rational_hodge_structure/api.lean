module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.pi_rational_hodge_structure
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.pi_rational_hodge_structure

public section

noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Membership in a `(p, q)` piece of the product Hodge structure on
`HX × (Fin m → HZ)` formed from `DX` and a family `D j` on `HZ`: under
`TensorProduct.prodRight` the first component lies in the `(p, q)` piece of
`DX`, and at every index `j` the `TensorProduct.piRight` coordinate of the
second component lies in the `(p, q)` piece of `D j`. -/
theorem prodPiRationalHodgeStructure_piece_mem
    {HX HZ : Type*} [AddCommGroup HX] [AddCommGroup HZ]
    [Module ℚ HX] [Module ℚ HZ]
    [FiniteDimensional ℚ HX] [FiniteDimensional ℚ HZ]
    {m : ℕ} (DX : RationalHodgeStructure HX)
    (D : Fin m → RationalHodgeStructure HZ) (pq : ℤ × ℤ)
    (y : ℂ ⊗[ℚ] (HX × (Fin m → HZ))) :
    y ∈ (prodRationalHodgeStructure DX (piRationalHodgeStructure D)).piece pq ↔
      (TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ) y).1 ∈ DX.piece pq ∧
      ∀ j : Fin m,
        TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => HZ)
          ((TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ) y).2) j ∈ (D j).piece pq := by
  have hprod : (prodRationalHodgeStructure DX (piRationalHodgeStructure D)).piece pq =
      (((DX.piece pq).prod ((piRationalHodgeStructure D).piece pq)).comap
        (TensorProduct.prodRight ℚ ℂ ℂ HX (Fin m → HZ)).toLinearMap) := by
    rw [prodRationalHodgeStructure.eq_def]
  have hpi : (piRationalHodgeStructure D).piece pq =
      ((Submodule.pi Set.univ fun j : Fin m => (D j).piece pq).comap
        (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => HZ)).toLinearMap) := by
    rw [piRationalHodgeStructure.eq_def]
  rw [hprod, hpi]
  simp only [Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ,
    forall_const]
  exact Iff.rfl

end HodgeAtoms

end
