module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_private.helpers_0
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- For any commutative ring `K` and `s : Spec K ⟶ T`, the pullback of the relative projective
line along `s` is the projective line over `K`. -/
@[blueprint "relative_line_fiber_iso"]
theorem relativeLineFiberIso (T : Scheme.{0}) (K : Type) [CommRing K]
    (s : Spec (.of K) ⟶ T) :
    Nonempty (pullback (ProjectiveSpace.toBase (Fin 2) T) s ≅
      TauCeti.AlgebraicGeometry.projectiveLine K) := by
  have hiso : IsIso (pullback.lift
      (Proj.projToSpec (Fin 2) K)
      (Proj.projMap (Fin 2) (ULift.{0} ℤ) K)
      (by apply terminal.hom_ext) :
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
        ProjectiveSpace (Fin 2) (Spec (.of K))) := by
    let : IsIso (terminal.from (Spec (.of (ULift.{0} ℤ)))) :=
      isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
    have h : IsPullback (Proj.projToSpec (Fin 2) K)
        (Proj.projMap (Fin 2) (ULift.{0} ℤ) K)
        (terminal.from (Spec (.of K)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
      (Proj.isPullback_projMap (Fin 2) (ULift.{0} ℤ) K).of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (asIso (terminal.from (Spec (.of (ULift.{0} ℤ)))))
        (by simp) (by simp) (by apply terminal.hom_ext) (by apply terminal.hom_ext)
    exact h.isoPullback.isIso_hom
  exact ⟨projectiveSpaceBaseChangeIso 1 s ≪≫
    (asIso (pullback.lift
      (Proj.projToSpec (Fin 2) K)
      (Proj.projMap (Fin 2) (ULift.{0} ℤ) K)
      (terminal.hom_ext _ _) :
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
        ProjectiveSpace (Fin 2) (Spec (.of K)))).symm ≪≫
    basisProjComparison K (Fin 2 → K) (Fin 2) (Pi.basisFun K (Fin 2))⟩

end HodgeAtoms
