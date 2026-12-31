module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_pullback_frames

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_determinant_invertible"]
theorem relativeCotangentDeterminant_invertible
    {S P W : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    [SmoothOfRelativeDimension d p] :
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
      ((SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)) := by
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules :=
    (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  obtain ⟨I, U, hcover, hframe⟩ := relativeCotangentPullback_frames p i d
  have hRaw := (HodgeAtoms.determinant_line_bundle_invertible W d
    ((Scheme.Modules.pullback i).obj Ω)).2 ⟨I, U, hcover, hframe⟩ |>.1
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W).prop_of_iso
    (SheafOfModules.exteriorPowerIso d ((Scheme.Modules.pullback i).obj Ω)).symm hRaw

end HodgeAtoms
