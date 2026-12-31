module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import Mathlib.RingTheory.Localization.BaseChange
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- Clearing denominators for a degree-zero localized loop class: some nonzero homogeneous
parameter polynomial `S`, homogeneous of degree `D`, times the class is represented by a
loop polynomial homogeneous of loop degree `2 * D`. -/
theorem exists_clearing_of_mem_localizedBorelLoopDegree_zero {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {e : LocalizedBorelLoopCohomology Y ℂ}
    (he : e ∈ localizedBorelLoopDegree Y ℂ 0) :
    ∃ (S : MvPolynomial Bool ℂ) (D : ℕ) (p : BorelLoopCohomologyRing Y ℂ),
      S ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} ∧
      S.IsHomogeneous D ∧ p ∈ borelLoopGrading Y (2 * D) ∧
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S) • e =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := by
  classical
  rw [localizedBorelLoopDegree_eq_span] at he
  have hsmul_tmul : ∀ (a : HomogeneousParameterLocalization ℂ)
      (x : HomogeneousParameterLocalization ℂ) (p : BorelLoopCohomologyRing Y ℂ),
      a • (x ⊗ₜ[MvPolynomial Bool ℂ] p) = (a * x) ⊗ₜ[MvPolynomial Bool ℂ] p := by
    intro a x p
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  have key : ∀ (s : MvPolynomial Bool ℂ) (p : BorelLoopCohomologyRing Y ℂ),
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s * p) := by
    intro s p
    calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) •
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p)
        = ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) *
            (1 : HomogeneousParameterLocalization ℂ)) ⊗ₜ[MvPolynomial Bool ℂ] p :=
          hsmul_tmul _ _ _
      _ = (s • (1 : HomogeneousParameterLocalization ℂ)) ⊗ₜ[MvPolynomial Bool ℂ] p := by
          rw [mul_one, Algebra.algebraMap_eq_smul_one]
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (s • p) :=
          TensorProduct.smul_tmul s 1 p
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s * p) := by
          rw [Algebra.smul_def]
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, s, m, hp, hs, hd, rfl⟩ := hx
    have hn : n = 2 * m := by omega
    refine ⟨s.val, m, p, s.property, hs, ?_, ?_⟩
    · rwa [hn] at hp
    · have h1 : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s.val *
          Localization.mk 1 s = 1 := by
        rw [Localization.mk_eq_mk'_apply, mul_comm]
        exact (IsLocalization.mk'_spec (S := HomogeneousParameterLocalization ℂ) 1 s).trans
          (map_one _)
      rw [hsmul_tmul, h1]
  | zero =>
    refine ⟨1, 0, 0, Submonoid.one_mem _, MvPolynomial.isHomogeneous_one Bool ℂ,
      (borelLoopGrading Y 0).zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨S1, D1, p1, hS1, hh1, hp1, he1⟩ := ihx
    obtain ⟨S2, D2, p2, hS2, hh2, hp2, he2⟩ := ihy
    have hcomm : ∀ z : LocalizedBorelLoopCohomology Y ℂ,
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S1) •
          ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S2) • z) =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S2) •
          ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S1) • z) := by
      intro z
      rw [← mul_smul, ← mul_smul, mul_comm]
    refine ⟨S1 * S2, D1 + D2,
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) S2 * p1 +
        algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) S1 * p2,
      Submonoid.mul_mem _ hS1 hS2, hh1.mul hh2, ?_, ?_⟩
    · have hg1 : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) S2 * p1 ∈
          borelLoopGrading Y (2 * D2 + 2 * D1) :=
        SetLike.mul_mem_graded (borelLoopAlgebraMap_mem_borelLoopGrading Y S2 D2 hh2) hp1
      have hg2 : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) S1 * p2 ∈
          borelLoopGrading Y (2 * D1 + 2 * D2) :=
        SetLike.mul_mem_graded (borelLoopAlgebraMap_mem_borelLoopGrading Y S1 D1 hh1) hp2
      have hdeg : 2 * (D1 + D2) = 2 * D2 + 2 * D1 := by ring
      rw [hdeg]
      exact add_mem hg1 (by rwa [show 2 * D1 + 2 * D2 = 2 * D2 + 2 * D1 by ring] at hg2)
    · rw [map_mul, smul_add, mul_smul, mul_smul, hcomm x, he1, he2, key S2 p1, key S1 p2,
        TensorProduct.tmul_add]
  | smul r x _ ih =>
    obtain ⟨S, D, p, hS, hh, hp, he⟩ := ih
    have hp' : r • p ∈ borelLoopGrading Y (2 * D) := by
      rw [mem_borelLoopGrading_iff] at hp ⊢
      intro n k hnk
      rw [Polynomial.coeff_smul, DirectSum.smul_apply, hp n k hnk, smul_zero]
    refine ⟨S, D, r • p, hS, hh, hp', ?_⟩
    have hcast : algebraMap ℂ (LocalizedBorelLoopCohomology Y ℂ) r =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (algebraMap ℂ (BorelLoopCohomologyRing Y ℂ) r) := by
      have h := ((Algebra.TensorProduct.includeRight (R := MvPolynomial Bool ℂ)
        (A := HomogeneousParameterLocalization ℂ)
        (B := BorelLoopCohomologyRing Y ℂ)).restrictScalars ℂ).commutes r
      simp only [AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply] at h
      exact h.symm
    rw [show (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S) •
        (r • x) = r • ((algebraMap (MvPolynomial Bool ℂ)
          (HomogeneousParameterLocalization ℂ) S) • x) from smul_comm _ _ _]
    calc r • ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) S) • x)
        = r • ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) := by
          rw [he]
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (r • p) := by
          rw [Algebra.smul_def r ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p),
            hcast, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            ← Algebra.smul_def r p]

end HodgeAtoms
