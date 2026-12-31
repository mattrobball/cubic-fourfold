module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».complex_projective_space_cohomology_ring.cp_cohomology_presentation_bijective
public import HodgeAtoms.Nodes.«def».complex_projective_space_cohomology_ring.cp_cohomology_presentation_surjective
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For every integer `r ≥ 1`, the graded rational singular cohomology cup-product algebra
`H*(ℂℙ^{r-1}; ℚ)` of TauCeti's standard topological complex projective space is presented by
`ℚ[t]/(t^r)` with `deg(t) = 2`, via the bijective graded `ℚ`-algebra homomorphism sending `t` to
the rational image `h ∈ H²(ℂℙ^{r-1}; ℚ)` of the integral topological first Chern class of the
weight-one associated line bundle. -/
@[blueprint "def.complex_projective_space_cohomology_ring"]
noncomputable def complexProjectiveSpaceCohomologyRing (r : ℕ) (hr : 1 ≤ r) :
    let X : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    let H : ℕ → Type := fun n ↦
      X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
    let c₁Z := integralLineFirstChernClass
      (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
      (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber
      (Module.finrank_self ℂ)
    let h : H 2 := (HodgeAtoms.integralCoefficientMap X 2).hom c₁Z
    let w : Unit → ℕ := fun _ ↦ 2
    letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
      MvPolynomial.weightedGradedAlgebra ℚ w
    let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
      ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
        Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
          exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
    letI : GradedAlgebra I.quotientGrading :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
    { φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H //
      φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 h ∧
      Function.Bijective φ } := by
  intro X H c₁Z h w I
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
    MvPolynomial.weightedGradedAlgebra ℚ w
  letI : GradedAlgebra I.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
  let ev : MvPolynomial Unit ℚ →ₐ[ℚ] DirectSum ℕ H :=
    (Polynomial.aeval (DirectSum.of H 2 h)).comp (MvPolynomial.uniqueAlgEquiv ℚ Unit).toAlgHom
  let f : (MvPolynomial Unit ℚ ⧸ I.toIdeal) →ₐ[ℚ] DirectSum ℕ H :=
    Ideal.Quotient.liftₐ I.toIdeal ev
      (fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        have h0 : (DirectSum.of H 2 h) ^ r = 0 := cpHyperplanePowZero r hr
        simp [ev, map_mul, map_pow, h0])
  refine ⟨{ toAlgHom := f, map_mem := ?_ }, ?_, ?_⟩
  · intro i x hx
    rw [HomogeneousIdeal.quotientGrading, TauCeti.GradedAlgebra.quotientPiece_def] at hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
    change f (Ideal.Quotient.mk I.toIdeal y) ∈ DirectSum.summand ℚ H i
    have hlift : f (Ideal.Quotient.mk I.toIdeal y) = ev y := rfl
    rw [hlift, y.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hwd := (MvPolynomial.mem_weightedHomogeneousSubmodule ℚ w i y).mp hy
      (MvPolynomial.mem_support_iff.mp hd)
    have hmon : MvPolynomial.monomial d (y.coeff d) =
        MvPolynomial.C (y.coeff d) *
          (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (d ()) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp
    rw [hmon, map_mul, map_pow]
    have hC : ev (MvPolynomial.C (y.coeff d)) =
        algebraMap ℚ (DirectSum ℕ H) (y.coeff d) := by
      simp [ev]
    have hX : ev (MvPolynomial.X ()) = DirectSum.of H 2 h := by
      simp [ev]
    rw [hC, hX, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have hdeg : d () • 2 = i := by
      rw [← hwd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp [w]
    rw [← hdeg]
    exact SetLike.pow_mem_graded (d ()) (DirectSum.of_mem_summand (R := ℚ) 2 h)
  · change ev (MvPolynomial.X ()) = DirectSum.of H 2 h
    simp [ev]
  · change Function.Bijective f
    exact ⟨cpCohomologyPresentationBijective r hr, cpCohomologyPresentationSurjective r hr⟩

end HodgeAtoms
