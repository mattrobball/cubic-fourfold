module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.dual_section

public noncomputable section

open CategoryTheory Opposite MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an ideal sheaf `I` on a scheme `X` and a global section `x` of `I`, evaluating the
canonical section of `Hom(I, O_X)` at `x` gives the image of `x` in `Γ(X)`. -/
theorem idealDualSection_value {X : Scheme.{u}} (I : X.IdealSheafData) (x : I.sections ⊤) :
    ((I.sheaf.ihomObjEquiv (𝟙_ X.Modules) ⊤
      (Scheme.Modules.unitHomEquivTop ((ihom I.sheaf).obj (𝟙_ X.Modules))
        (idealDualSection I))).val.app
        (op (Over.mk (𝟙 (⊤ : X.Opens))))) ((I.sheafSectionsEquiv ⊤).symm x) = x.val := by
  have hsec : Scheme.Modules.unitHomEquivTop ((ihom I.sheaf).obj (𝟙_ X.Modules))
      (idealDualSection I)
      = (I.sheaf.ihomObjEquiv (𝟙_ X.Modules) ⊤).symm
          (SheafOfModules.Hom.over I.sheafι ⊤) := by
    change Scheme.Modules.unitHomEquivTop ((ihom I.sheaf).obj (𝟙_ X.Modules))
        (curry (C := X.Modules) ((ρ_ I.sheaf).hom ≫ I.sheafι))
      = (I.sheaf.ihomObjEquiv (𝟙_ X.Modules) ⊤).symm
          (SheafOfModules.Hom.over I.sheafι ⊤)
    rw [HodgeAtoms.curry_rightUnitor_eq_unitHomEquivTop_symm]
    exact Equiv.apply_symm_apply _ _
  have houter : (I.sheaf.ihomObjEquiv (𝟙_ X.Modules) ⊤
      (Scheme.Modules.unitHomEquivTop ((ihom I.sheaf).obj (𝟙_ X.Modules))
        (idealDualSection I))) = SheafOfModules.Hom.over I.sheafι ⊤ := by
    rw [hsec]
    exact Equiv.apply_symm_apply _ _
  rw [houter]
  change Scheme.Modules.Hom.app I.sheafι ⊤ ((I.sheafSectionsEquiv ⊤).symm x) = x.val
  rw [← I.coe_sheafSectionsEquiv_apply]
  exact congrArg Subtype.val (LinearEquiv.apply_symm_apply (I.sheafSectionsEquiv ⊤) x)

end HodgeAtoms.Stack
