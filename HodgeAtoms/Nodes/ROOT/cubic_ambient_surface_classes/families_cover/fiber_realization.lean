module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.fiber_specialization
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.homogeneous_generators
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.reduced_quotient
public import Mathlib.RingTheory.Noetherian.Defs
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Encodable.Pi

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Every reduced closed subscheme of an embedded fiber is a scheme-theoretic fiber of
one of the finite-degree-profile incidences, over the original fiber. -/
@[blueprint "projective_generator_incidence_realization"]
theorem universalGeneratorIncidence_realizes {R : Type} [CommRing R] [IsNoetherianRing R]
    {n : ℕ} {B X : Scheme.{0}} (p : B ⟶ Spec (.of R)) (π : X ⟶ B)
    (a : X ⟶ Proj (homogeneousSubmodule (Fin n) R))
    (ha : a ≫ Proj.projToSpec (Fin n) R = π ≫ p)
    (b : Spec (.of R) ⟶ B) (hb : b ≫ p = 𝟙 _)
    [IsClosedImmersion (pullback.fst π b ≫ a)]
    {Z : Scheme.{0}} [IsReduced Z] (j : Z ⟶ pullback π b) [IsClosedImmersion j] :
    ∃ degrees : List ℕ,
      let d := fun k : Fin degrees.length => degrees[k.val]
      let A := MvPolynomial (Σ k, {m : Fin n →₀ ℕ // m.degree = d k}) R
      let c := Spec.map (CommRingCat.ofHom (algebraMap R A))
      let q := pullback.fst p c
      let W := universalGeneratorIncidence p π a ha d
      let f := W.hom ≫ pullback.fst q π
      ∃ (t : Spec (.of R) ⟶ pullback p c) (e : pullback f t ≅ Z),
        t ≫ q = b ∧
          e.hom ≫ j ≫ pullback.fst π b = pullback.fst f t ≫ W.hom ≫ pullback.snd q π ∧
          e.hom ≫ j ≫ pullback.snd π b = pullback.snd f t := by
  let a₀ := pullback.fst π b ≫ a
  let I := ProjectiveSpectrum.vanishingIdeal (Set.range (j ≫ a₀))
  obtain ⟨e, he⟩ := projectiveReducedClosedSubschemeQuotient (j ≫ a₀)
  obtain ⟨degrees, g, hg, hgen⟩ := projectiveFiniteHomogeneousGenerators I
  let d (k : Fin degrees.length) := degrees[k.val]
  let forms (k : Fin degrees.length) : homogeneousSubmodule (Fin n) R (d k) := ⟨g k, hg k⟩
  obtain ⟨t, ht, -, u, v, hu₁, hu₂, huv⟩ :=
    universalGeneratorIncidence_fiber p π a ha b hb d forms I hgen
  let i := projectiveHomogeneousQuotientImmersion I
  have heI : e.hom ≫ j ≫ a₀ = i := he
  have : IsClosedImmersion a₀ := inferInstanceAs (IsClosedImmersion (pullback.fst π b ≫ a))
  have hZ : IsPullback j e.inv a₀ i :=
    IsPullback.of_vert_isIso_mono ⟨by
      calc
        j ≫ a₀ = e.inv ≫ (e.hom ≫ j ≫ a₀) := by simp only [← Category.assoc, e.inv_hom_id, Category.id_comp]
        _ = e.inv ≫ i := congrArg (fun k => e.inv ≫ k) heI⟩
  let comparison := huv.isoIsPullback _ _ hZ
  have hcomparison : comparison.hom ≫ j = u := IsPullback.isoIsPullback_hom_fst _ _ huv hZ
  refine ⟨degrees, t, comparison, ht, ?_, ?_⟩
  · rw [← Category.assoc, hcomparison]
    exact hu₁
  · rw [← Category.assoc, hcomparison]
    exact hu₂

end HodgeAtoms
