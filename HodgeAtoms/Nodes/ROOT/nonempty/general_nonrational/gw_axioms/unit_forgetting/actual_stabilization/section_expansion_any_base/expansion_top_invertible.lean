module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.curry_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.cokernel_lift_iso

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed Limits

/-- Where the section is absent, the expansion sheaf is a line bundle. -/
theorem expansionSheaf_top_isInvertible {X : Scheme.{u}} (J : X.IdealSheafData)
    (hJ : J.IsEffectiveCartier) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (expansionSheaf X ⊤ J) := by
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨J.sheaf, hJ.isInvertible_sheaf⟩
  have hL := L.dual.property
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj] at hL
  have hi : IsIso (idealDualSection (⊤ : X.IdealSheafData)) := by
    rw [idealDualSection_def]
    exact isIso_curry_rightUnitor_comp_of_isIso (C := X.Modules)
      (⊤ : X.IdealSheafData).sheafι
  rw [expansionSheaf_def, expansionSheafMap_def]
  obtain ⟨e⟩ := cokernel_biprodLift_iso_snd (C := X.Modules)
    (idealDualSection (⊤ : X.IdealSheafData)) (idealDualSection J)
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso e.symm hL

end HodgeAtoms.Stack
