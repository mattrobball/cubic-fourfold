module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import TauCeti.RingTheory.GradedAlgebra.Basic

public noncomputable section

open MvPolynomial
open scoped TensorProduct
namespace HodgeAtoms

local notation "P" => MvPolynomial Bool ℂ
local notation "K" => HomogeneousParameterLocalization ℂ
set_option quotPrecheck false in
local notation "D" => Submonoid.closure {f : P | f ≠ 0 ∧ ∃ m : ℕ, f.IsHomogeneous m}
local notation "L[" F "]" => LocalizedBorelLoopCohomology F ℂ
local notation "G[" F "]" => localizedBorelLoopDegree F ℂ

/-- The shear sends each homogeneous polynomial to another of the same degree. -/
private theorem shiftPolynomialImage (b : ℤ) (p : P) (m : ℕ) (hp : p.IsHomogeneous m) :
    ∃ q : P, q.IsHomogeneous m ∧ homogeneousParameterTranslationAlgEquiv ℂ b
      (algebraMap P K p) = algebraMap P K q := by
  let v : Bool → P := fun i => if i then X true - C (b : ℂ) * X false else X false
  have hv : ∀ i, (v i).IsHomogeneous 1 := by
    intro i
    cases i
    · exact isHomogeneous_X ℂ false
    · exact (isHomogeneous_X ℂ true).sub (isHomogeneous_C_mul_X (b : ℂ) false)
  have e : (homogeneousParameterTranslationAlgEquiv ℂ b).toRingHom.comp (algebraMap P K) =
      (algebraMap P K).comp (aeval v : P →ₐ[ℂ] P).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      exact (homogeneousParameterTranslationAlgEquiv ℂ b).commutes c
    · intro i
      change homogeneousParameterTranslationAlgEquiv ℂ b (algebraMap P K (X i)) =
        algebraMap P K (aeval v (X i : P))
      rw [aeval_X]
      cases i
      · exact (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.1
      · exact (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1
  refine ⟨aeval v p, ?_, RingHom.congr_fun e p⟩
  change (eval₂ C v p).IsHomogeneous m
  simpa only [one_mul] using hp.eval₂ C v (isHomogeneous_C Bool) hv

variable (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- The scalar embedding doubles polynomial degree. Use the fraction 1/p to read off
the degree of each nonzero homogeneous polynomial directly from the localized grading. -/
private theorem shiftParameterDegree [GradedRing G[F]] (p : P) (m : ℕ) (hp : p.IsHomogeneous m) :
    algebraMap K L[F] (algebraMap P K p) ∈ G[F] (2 * (m : ℤ)) := by
  by_cases hz : p = 0
  · rw [hz, map_zero, map_zero]
    exact (G[F] _).zero_mem
  let s : ↥D := ⟨p, Submonoid.subset_closure ⟨hz, m, hp⟩⟩
  let t := IsLocalization.mk' K 1 s
  have ht : algebraMap K L[F] t ∈ G[F] (-(2 * (m : ℤ))) := by
    rw [localizedBorelLoopDegree_eq_span]
    apply Submodule.subset_span
    refine ⟨1, 0, s, m, SetLike.one_mem_graded (borelLoopGrading F), hp, by simp, ?_⟩
    rw [Localization.mk_eq_mk'_apply]
    rfl
  have h : t * algebraMap P K p = 1 :=
    (IsLocalization.mk'_spec (S := K) 1 s).trans (map_one _)
  have h' : algebraMap P K p * t = 1 := (mul_comm _ _).trans h
  apply TauCeti.GradedAlgebra.mem_of_mul_mul_eq_self G[F] (neg_add_cancel _) ht
  · rw [← map_mul, h, map_one]
    exact SetLike.one_mem_graded G[F]
  · rw [← map_mul, h', map_one]
    exact SetLike.one_mem_graded G[F]
  · rw [← map_mul, h', map_one, one_mul]

/-- Fractions of homogeneous parameters and their shears have equal cohomological degree. -/
private theorem shiftFractionDegree [GradedRing G[F]] (b : ℤ) (p : P) (m : ℕ)
    (hp : p.IsHomogeneous m) (s : ↥D) (n : ℕ) (hs : s.val.IsHomogeneous n) :
    let t := algebraMap P K p * IsLocalization.mk' K 1 s
    let d := 2 * (m : ℤ) + -(2 * (n : ℤ))
    algebraMap K L[F] t ∈ G[F] d ∧
      algebraMap K L[F] (homogeneousParameterTranslationAlgEquiv ℂ b t) ∈ G[F] d := by
  let e := homogeneousParameterTranslationAlgEquiv ℂ b
  have inv (a : K ≃ₐ[ℂ] K) (ha : algebraMap K L[F] (a (algebraMap P K s.val)) ∈
      G[F] (2 * (n : ℤ))) :
      algebraMap K L[F] (a (IsLocalization.mk' K 1 s)) ∈ G[F] (-(2 * (n : ℤ))) := by
    apply TauCeti.GradedAlgebra.mem_of_mul_mul_eq_self G[F] (add_neg_cancel _) ha
    · rw [← map_mul, ← map_mul, IsLocalization.mk'_spec', map_one, map_one, map_one]
      exact SetLike.one_mem_graded G[F]
    · rw [← map_mul, ← map_mul, IsLocalization.mk'_spec, map_one, map_one, map_one]
      exact SetLike.one_mem_graded G[F]
    · rw [← map_mul, ← map_mul a, IsLocalization.mk'_spec, map_one, map_one, map_one, one_mul]
  obtain ⟨p', hp', ep⟩ := shiftPolynomialImage b p m hp
  obtain ⟨s', hs', es⟩ := shiftPolynomialImage b s.val n hs
  dsimp only
  constructor
  · rw [map_mul]
    exact SetLike.mul_mem_graded (shiftParameterDegree F p m hp)
      (inv (AlgEquiv.refl (R := ℂ) (A₁ := K)) (shiftParameterDegree F s.val n hs))
  · rw [map_mul, map_mul, ep]
    exact SetLike.mul_mem_graded (shiftParameterDegree F p' m hp')
      (inv e (by rw [show e (algebraMap P K s.val) = _ from es]; exact shiftParameterDegree F s' n hs'))

/-- Translation in the equivariant variable preserves the grading on localized loops. -/
theorem localizedBorelTranslate_mem_degree (ht : ∀ (t : ℂˣ) (x : F), t • x = x)
    (b d : ℤ) (x : L[F]) (hx : x ∈ G[F] d) :
    localizedBorelTranslate F ht b x ∈ G[F] d := by
  let : GradedRing G[F] :=
    { localizedBorelLoopDegreeGradedMonoid F ℂ,
      DirectSum.IsInternal.chooseDecomposition G[F] (localizedBorelLoopDegree_isInternal F ℂ) with }
  let T := localizedBorelTranslate F ht b
  -- Test the translate of the degree-d projection on additive generators.
  let good : AddSubmonoid L[F] :=
    { carrier := {y | T (DirectSum.decompose G[F] y d) ∈ G[F] d}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, DirectSum.decompose_zero, DirectSum.zero_apply,
          Submodule.coe_zero, map_zero]
        exact (G[F] d).zero_mem
      add_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, DirectSum.decompose_add, DirectSum.add_apply,
          Submodule.coe_add, map_add]
        exact (G[F] d).add_mem hu hv }
  have pure (i : ℤ) (y : L[F]) (hy : y ∈ G[F] i) (hTy : T y ∈ G[F] i) : y ∈ good := by
    change T (DirectSum.decompose G[F] y d) ∈ G[F] d
    by_cases e : i = d
    · subst i
      rw [DirectSum.decompose_of_mem_same _ hy]
      exact hTy
    · rw [DirectSum.decompose_of_mem_ne _ hy e, map_zero]
      exact (G[F] d).zero_mem
  let E := trivialActionLocalizedEquiv F ht
  have spec := trivialActionLocalizedHom_spec F ht
  have tm (a : OrdinaryCohomologyRing F ℂ) (s : K) :
      E (s ⊗ₜ[ℂ] a) = algebraMap K L[F] s * E ((1 : K) ⊗ₜ[ℂ] a) := by
    dsimp only [E]
    rw [spec.2.1, spec.2.1, spec.1, spec.1]
    change _ = (s ⊗ₜ[P] (1 : BorelLoopCohomologyRing F ℂ)) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have allGood (y : L[F]) : y ∈ good := by
    obtain ⟨u, rfl⟩ := E.surjective y
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact good.add_mem hu hv
    | tmul s a =>
      induction a using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact good.zero_mem
      | add a a' ha ha' =>
        rw [TensorProduct.tmul_add, map_add]
        exact good.add_mem ha ha'
      | of k a =>
        let v : OrdinaryCohomologyRing F ℂ := DirectSum.of _ k a
        have hv : E ((1 : K) ⊗ₜ[ℂ] v) ∈ G[F] (k : ℤ) := by
          dsimp only [E, v]
          rw [spec.2.1, spec.1, ordinaryToBorelCohomology_apply_of]
          apply localizedBorelLoopDegree_one
          apply (mem_borelLoopGrading_iff _ _ _).mpr
          intro n i hne
          rw [Polynomial.coeff_C]
          split_ifs with hn
          · exact DirectSum.of_eq_of_ne _ _ _ (by omega)
          · exact DirectSum.zero_apply _
        obtain ⟨⟨p, u⟩, rfl⟩ := IsLocalization.mk'_surjective D s
        have hu : ∃ n, u.val.IsHomogeneous n := by
          obtain ⟨u, hu⟩ := u
          induction hu using Submonoid.closure_induction with
          | mem u h => exact h.2
          | one => exact ⟨0, isHomogeneous_one Bool ℂ⟩
          | mul u v _ _ hu hv =>
            obtain ⟨i, hi⟩ := hu
            obtain ⟨j, hj⟩ := hv
            exact ⟨i+j, hi.mul hj⟩
        obtain ⟨n, hn⟩ := hu
        change E (IsLocalization.mk' K p u ⊗ₜ[ℂ] v) ∈ good
        have eq : IsLocalization.mk' K p u = algebraMap P K p * IsLocalization.mk' K 1 u := by
          rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
        rw [eq, ← sum_homogeneousComponent p, map_sum, Finset.sum_mul,
          TensorProduct.sum_tmul, map_sum]
        refine good.sum_mem fun m _ => ?_
        have hm := shiftFractionDegree F b (homogeneousComponent m p) m
          (homogeneousComponent_mem m p) u n hn
        refine pure (2 * (m : ℤ) + -(2 * (n : ℤ)) + k) _ ?_ ?_
        · rw [tm]
          exact SetLike.mul_mem_graded hm.1 hv
        · dsimp only [T, E]
          rw [spec.2.2.1, tm]
          exact SetLike.mul_mem_graded hm.2 hv
  have h : T (DirectSum.decompose G[F] x d) ∈ G[F] d := allGood x
  rw [DirectSum.decompose_of_mem_same _ hx] at h
  exact h

end HodgeAtoms
