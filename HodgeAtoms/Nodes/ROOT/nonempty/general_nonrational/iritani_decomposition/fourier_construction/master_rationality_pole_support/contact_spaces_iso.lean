module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MarkedCurveSections
theorem contact_spaces_iso {n : ℕ} {x y : (markedCurveStack.{0} n).CoGrothendieck}
    (f : x ⟶ y) (e : x.base ≅ y.base) (h : f.base = e.hom) :
    IsIso ((contact_spaces n).map f) ∧
    (contact_spaces n).map f ≫ (familyOf y.fiber).space.hom.hom =
      (familyOf x.fiber).space.hom.hom ≫ yoneda.map e.hom ∧
    ∀ j, ((familyOf x.fiber).marking j).hom ≫ (contact_spaces n).map f =
      yoneda.map e.hom ≫ ((familyOf y.fiber).marking j).hom := by
  obtain ⟨hp,hm⟩ := markedLift_arrow_cartesian f
  rw [← h]
  exact ⟨hp.isIso_fst_of_isIso (by rw [h]; infer_instance), hp.w, hm⟩

end HodgeAtoms.Stack
