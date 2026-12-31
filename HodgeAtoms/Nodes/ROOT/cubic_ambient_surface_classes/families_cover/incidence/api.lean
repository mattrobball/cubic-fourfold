module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.quotient_immersion
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.universal_ideal
import all HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The incidence map, together with its map to the projective spectrum of the universal
quotient, is the pullback of the coefficient base change of projective space along the
quotient immersion, and that base change map has the two expected projections. -/
theorem universalGeneratorIncidence_spec {R σ ι : Type} [CommRing R] [Finite σ]
    {B X : Scheme.{0}} (p : B ⟶ Spec (.of R)) (π : X ⟶ B)
    (a : X ⟶ Proj (homogeneousSubmodule σ R)) (ha : a ≫ Proj.projToSpec σ R = π ≫ p)
    (d : ι → ℕ) :
    let A := MvPolynomial (Σ j, {m : σ →₀ ℕ // m.degree = d j}) R
    let c := Spec.map (CommRingCat.ofHom (algebraMap R A))
    ∃ (a' : pullback (pullback.fst p c) π ⟶ Proj (homogeneousSubmodule σ A))
      (wJ : (universalGeneratorIncidence p π a ha d).left ⟶
        Proj (universalGeneratorIdeal (σ := σ) R d).quotientGrading),
      IsPullback (universalGeneratorIncidence p π a ha d).hom wJ a'
        (projectiveHomogeneousQuotientImmersion (universalGeneratorIdeal (σ := σ) R d)) ∧
      a' ≫ Proj.projToSpec σ A =
        pullback.fst (pullback.fst p c) π ≫ pullback.snd p c ∧
      a' ≫ Proj.projMap σ R A = pullback.snd (pullback.fst p c) π ≫ a := by
  intro A c
  let q := pullback.fst p c
  let e := pullback.snd p c
  let t := pullback.fst q π
  let x := pullback.snd q π
  have hc : (t ≫ e) ≫ c = (x ≫ a) ≫ Proj.projToSpec σ R := by
    simp only [Category.assoc, ha, t, e, q, x]
    rw [← pullback.condition (f := p) (g := c), pullback.condition_assoc]
  refine ⟨(Proj.isPullback_projMap σ R A).lift (t ≫ e) (x ≫ a) hc,
    pullback.snd _ (projectiveHomogeneousQuotientImmersion (universalGeneratorIdeal R d)), ?_,
    (Proj.isPullback_projMap σ R A).lift_fst _ _ _,
    (Proj.isPullback_projMap σ R A).lift_snd _ _ _⟩
  exact IsPullback.of_hasPullback _ _

end HodgeAtoms
