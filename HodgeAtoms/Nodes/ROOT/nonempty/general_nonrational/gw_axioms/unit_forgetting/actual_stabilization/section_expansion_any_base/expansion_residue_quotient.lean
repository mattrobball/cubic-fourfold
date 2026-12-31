module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits MonoidalCategory MonoidalClosed

/-- Projection to the dual of the first ideal modulo its canonical section
defines a quotient of the expansion sheaf killing the second summand. -/
theorem expansionSheaf_residueQuotient {C : Scheme.{u}} (I J : C.IdealSheafData) :
    let k := biprod.inr ≫ cokernel.π (C := C.Modules) (expansionSheafMap C I J) ≫
      eqToHom (expansionSheaf_def C I J).symm
    ∃ q : expansionSheaf C I J ⟶ cokernel (C := C.Modules) (idealDualSection I),
      Epi q ∧ k ≫ q = 0 := by
  let A := (ihom (C := C.Modules) I.sheaf).obj (Scheme.Modules.unit C)
  let B := (ihom (C := C.Modules) J.sheaf).obj (Scheme.Modules.unit C)
  let π := cokernel.π (C := C.Modules) (idealDualSection I)
  let r := (biprod.fst : A ⊞ B ⟶ A) ≫ π
  have hr : expansionSheafMap C I J ≫ r = 0 := by
    unfold r π
    rw [expansionSheafMap_def, biprod.lift_fst_assoc, cokernel.condition]
  let Q := cokernel.desc (expansionSheafMap C I J) r hr
  have hQ : cokernel.π (expansionSheafMap C I J) ≫ Q = r := cokernel.π_desc _ _ _
  have : Epi (cokernel.π (expansionSheafMap C I J) ≫ Q) := by
    rw [hQ]
    unfold r π
    infer_instance
  have : Epi Q := epi_of_epi (cokernel.π (expansionSheafMap C I J)) Q
  refine ⟨eqToHom (expansionSheaf_def C I J) ≫ Q, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    hQ]
  unfold r
  rw [biprod.inr_fst_assoc, zero_comp]

end HodgeAtoms.Stack
