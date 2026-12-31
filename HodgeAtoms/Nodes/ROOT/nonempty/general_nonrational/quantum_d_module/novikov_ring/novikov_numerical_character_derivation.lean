module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation
public import Mathlib.RingTheory.Derivation.Lie
import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes (effectiveNumericalCurveClasses)

/-- The numerical character of a degree-two cohomology class acts by a derivation
on the graded Novikov ring. -/
@[blueprint "novikov_numerical_character_derivation"]
theorem novikovNumericalCharacterDerivation
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstance
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let pairing := Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2
    let Λ := novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
    letI : Module ℂ Λ := Algebra.toModule
    ∃ D : Derivation ℂ Λ Λ,
      ∀ (a : Λ) (d : effectiveNumericalCurveClasses Y.over.hom),
        (D a).1.coeff d = pairing ξ d.1 * a.1.coeff d := by
  intro pairing
  let χ := (pairing ξ).comp (effectiveNumericalCurveClasses Y.over.hom).subtype
  unfold novikovRing
  obtain ⟨D, hD, -⟩ := (HodgeAtoms.ESeries.character_derivation _ _ χ).2
  exact ⟨D, hD⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
