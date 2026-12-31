module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.universal_ideal
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion
public import Hironaka.Algebra.Proj.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The scheme of common zeros of the universal homogeneous generators on a family with
a map to projective space, after adjoining the coefficients to its base. -/
@[blueprint "projective_universal_generator_incidence"]
noncomputable def universalGeneratorIncidence {R σ ι : Type} [CommRing R] [Finite σ]
    {B X : Scheme.{0}} (p : B ⟶ Spec (.of R)) (π : X ⟶ B)
    (a : X ⟶ Proj (homogeneousSubmodule σ R)) (ha : a ≫ Proj.projToSpec σ R = π ≫ p)
    (d : ι → ℕ) :
    let A := MvPolynomial (Σ j, {m : σ →₀ ℕ // m.degree = d j}) R
    let c := Spec.map (CommRingCat.ofHom (algebraMap R A))
    Over (pullback (pullback.fst p c) π) := by
  dsimp only
  let A := MvPolynomial (Σ j, {m : σ →₀ ℕ // m.degree = d j}) R
  let c := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let q := pullback.fst p c
  let e := pullback.snd p c
  let t := pullback.fst q π
  let x := pullback.snd q π
  have hc : (t ≫ e) ≫ c = (x ≫ a) ≫ Proj.projToSpec σ R := by
    simp only [Category.assoc, ha, t, e, q, x]
    rw [← pullback.condition (f := p) (g := c), pullback.condition_assoc]
  let a' := (Proj.isPullback_projMap σ R A).lift (t ≫ e) (x ≫ a) hc
  exact Over.mk (pullback.fst a'
    (projectiveHomogeneousQuotientImmersion (universalGeneratorIdeal R d)))

/-- The incidence scheme is a closed subscheme of the family with coefficient parameters. -/
theorem universalGeneratorIncidence_isClosedImmersion {R σ ι : Type} [CommRing R] [Finite σ]
    {B X : Scheme.{0}} (p : B ⟶ Spec (.of R)) (π : X ⟶ B)
    (a : X ⟶ Proj (homogeneousSubmodule σ R)) (ha : a ≫ Proj.projToSpec σ R = π ≫ p)
    (d : ι → ℕ) :
    IsClosedImmersion (universalGeneratorIncidence p π a ha d).hom := by
  change IsClosedImmersion (pullback.fst _
    (projectiveHomogeneousQuotientImmersion (universalGeneratorIdeal (σ := σ) R d)))
  letI : IsClosedImmersion
      (projectiveHomogeneousQuotientImmersion (universalGeneratorIdeal (σ := σ) R d)) :=
    projectiveHomogeneousQuotientImmersion_isClosedImmersion _
  infer_instance

end HodgeAtoms
