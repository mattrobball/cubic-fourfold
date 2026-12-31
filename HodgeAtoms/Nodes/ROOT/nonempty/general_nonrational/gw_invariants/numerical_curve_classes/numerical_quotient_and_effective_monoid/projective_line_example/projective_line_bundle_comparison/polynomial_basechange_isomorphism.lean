module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

/-- The canonical polynomial coefficient-change map identifies the Proj of the two-variable complex polynomial ring with the native projective line over Spec ℂ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_basechange_isomorphism"]
theorem HodgeAtoms.polynomialProjectiveLineBaseChange_isIso :
    IsIso (pullback.lift
      (Proj.projToSpec (Fin 2) ℂ)
      (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)
      (by apply terminal.hom_ext) :
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ⟶
        ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))) := by
  let : IsIso (terminal.from (Spec (CommRingCat.of (ULift.{0} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have h : IsPullback (Proj.projToSpec (Fin 2) ℂ)
      (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)
      (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
    (Proj.isPullback_projMap (Fin 2) (ULift.{0} ℤ) ℂ).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (terminal.from (Spec (CommRingCat.of (ULift.{0} ℤ)))))
    (by simp) (by simp) (by apply terminal.hom_ext) (by apply terminal.hom_ext)
  exact h.isoPullback.isIso_hom
