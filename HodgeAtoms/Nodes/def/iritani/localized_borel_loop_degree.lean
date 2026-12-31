module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
public import TauCeti.RingTheory.GradedAlgebra.FiniteType

@[expose] public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "denominators[" R "]" =>
  Submonoid.closure {f : MvPolynomial Bool R | f ≠ 0 ∧ ∃ m : ℕ, f.IsHomogeneous m}

/-- The degree-`d` submodule after homogeneous localization, spanned by fractions
whose polynomial numerator degree minus their cohomological denominator degree is `d`. -/
@[blueprint "def.iritani.localized_borel_loop_degree"]
def localizedBorelLoopDegree (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] (d : ℤ) :
    Submodule R (LocalizedBorelLoopCohomology Y R) :=
  Submodule.span R
    {a | ∃ (p : BorelLoopCohomologyRing Y R) (n : ℕ)
        (s : ↥denominators[R]) (m : ℕ),
        p ∈ borelLoopGrading Y n ∧ s.val.IsHomogeneous m ∧
          (n : ℤ) - 2 * (m : ℤ) = d ∧
          a = Localization.mk 1 s ⊗ₜ[MvPolynomial Bool R] p}

/-- Multiplication of homogeneous fractions adds their degrees in the localized ring. -/
instance localizedBorelLoopDegreeGradedMonoid (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] :
    SetLike.GradedMonoid (localizedBorelLoopDegree Y R) where
  one_mem := by
    apply Submodule.subset_span
    refine ⟨1, 0, 1, 0, SetLike.one_mem_graded (borelLoopGrading Y),
      (MvPolynomial.isHomogeneous_one Bool R), by norm_num, ?_⟩
    simp [Localization.mk_one_eq_algebraMap, Algebra.TensorProduct.one_def]
  mul_mem := by
    intro i j a b ha hb
    let G := localizedBorelLoopDegree Y R (i + j)
    apply Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ G) _ _ _ _ _ _ _ ha hb
    · rintro _ _ ⟨p, n, s, m, hp, hs, hd, rfl⟩ ⟨q, n', t, m', hq, ht, hd', rfl⟩
      apply Submodule.subset_span
      refine ⟨p * q, n + n', s * t, m + m', SetLike.mul_mem_graded hp hq, hs.mul ht,
        by omega, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [Localization.mk_eq_mk'_apply, ← IsLocalization.mk'_mul, one_mul]
    · intro b _
      rw [zero_mul]
      exact G.zero_mem
    · intro a _
      rw [mul_zero]
      exact G.zero_mem
    · intro a b c _ _ _ hac hbc
      rw [add_mul]
      exact G.add_mem hac hbc
    · intro a b c _ _ _ hab hac
      rw [mul_add]
      exact G.add_mem hab hac
    · intro r a b _ _ hab
      rw [smul_mul_assoc]
      exact G.smul_mem r hab
    · intro r a b _ _ hab
      rw [mul_smul_comm]
      exact G.smul_mem r hab

end HodgeAtoms
