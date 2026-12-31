module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The projective line over `ℂ`, in its base-change model, is a curve over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve"]
theorem projectiveLine_isCurveOver :
    let S := Spec (CommRingCat.of ℂ)
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : P.left.Over S := ⟨P.hom⟩
    P.left.IsCurveOver ℂ := by
  intro S P
  let _ : P.left.Over S := ⟨P.hom⟩
  have hsm : SmoothOfRelativeDimension 1 P.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  have h := projectiveLineChernEulerDegree
  extract_lets X fundamental R a Q hR t hp h' e O at h
  have hQ : IsIntegral Q :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 1).1
  have hne : Nonempty P.left := ⟨e.hom (Nonempty.some inferInstance)⟩
  have hI : IsIntegral P.left := isIntegral_of_isOpenImmersion e.inv
  have hp' : IsProper (P.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have hs : SmoothOfRelativeDimension 1 (P.left ↘ Spec (CommRingCat.of ℂ)) := hsm
  exact Scheme.IsCurveOver.of_smooth ℂ P.left

end HodgeAtoms
