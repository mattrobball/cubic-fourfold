module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.laurent_scalar_fixing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_completion_lift_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.laurent_scalar_fixing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_eqToHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.MvPolynomial.Basic

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- Uniform joint-ideal bound for the raw tensor map: with `m = max mb n`, where `mb` is the
bulk filtration bound for `n`, the map `Algebra.TensorProduct.map (AlgHom.id ℂ _) φ` sends
the joint ideal `J m` (span of pure tensors whose curve factor has weight `≥ m + 1` or whose
bulk factor lies in bulk level `m`) into `J n`. -/
private theorem bulkLinearSubstitutionRawJointBound {S : Type} [CommRing S] [Algebra ℂ S]
    {Mon : Type} [AddCommMonoid Mon] (wt : Mon → ℝ)
    {d : {k : ℕ // 0 < k} → ℕ} {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) →ₐ[ℂ]
        TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k)
    {J : ℕ → Ideal ((S ⊗[ℂ] AddMonoidAlgebra ℂ Mon) ⊗[ℂ]
      TensorProduct ℂ (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
        (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))}
    (hJ : ∀ n, (J n).restrictScalars ℂ = Submodule.span ℂ
      {p | ∃ (s : S) (mm : AddMonoidAlgebra ℂ Mon) (b : TensorProduct ℂ
          (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))),
        p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
          (mm ∈ AddMonoidAlgebra.supported ℂ ℂ {a : Mon | ((n + 1 : ℕ) : ℝ) ≤ wt a} ∨
            b ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 n)}) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ x ∈ J m,
      Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ Mon)) φ x ∈ J n := by
  intro n
  obtain ⟨mb, hmb⟩ := bulkLinearSubstitutionSuperPolyFiltration j hj M hM φ hφ n
  refine ⟨max mb n, fun x hx => ?_⟩
  have hJBanti : Antitone (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 :=
    antitone_nat_of_succ_le
      (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).2.2.2.2.1
  have hx' : x ∈ Submodule.span ℂ
      {p | ∃ (s : S) (mm : AddMonoidAlgebra ℂ Mon) (b : TensorProduct ℂ
          (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
          (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))),
        p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
          (mm ∈ AddMonoidAlgebra.supported ℂ ℂ
              {a : Mon | ((max mb n + 1 : ℕ) : ℝ) ≤ wt a} ∨
            b ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 (max mb n))} := by
    rw [← hJ (max mb n)]
    exact hx
  have hgoal : Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ Mon)) φ x ∈
      Submodule.span ℂ
        {p | ∃ (s : S) (mm : AddMonoidAlgebra ℂ Mon) (b : TensorProduct ℂ
            (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ)
            (ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))),
          p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
            (mm ∈ AddMonoidAlgebra.supported ℂ ℂ {a : Mon | ((n + 1 : ℕ) : ℝ) ≤ wt a} ∨
              b ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 n)} := by
    induction hx' using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨s, mm, b, rfl, hcase⟩ := hy
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        apply Submodule.subset_span
        refine ⟨s, mm, φ b, rfl, ?_⟩
        rcases hcase with hmm | hb
        · left
          refine AddMonoidAlgebra.supported_mono (s := {a : Mon | ((max mb n + 1 : ℕ) : ℝ) ≤ wt a})
            (t := {a : Mon | ((n + 1 : ℕ) : ℝ) ≤ wt a}) ?_ hmm
          intro a ha
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((max mb n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (le_max_right mb n) 1
          exact le_trans hcast ha
        · right
          exact hmb b (hJBanti (le_max_left mb n) hb)
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | add y z hy hz ihy ihz =>
        have hyJ : y ∈ J (max mb n) := by
          rw [← hJ (max mb n)] at hy
          exact hy
        have hzJ : z ∈ J (max mb n) := by
          rw [← hJ (max mb n)] at hz
          exact hz
        rw [map_add]
        exact add_mem (ihy hyJ) (ihz hzJ)
    | smul c y hy ih =>
        have hyJ : y ∈ J (max mb n) := by
          rw [← hJ (max mb n)] at hy
          exact hy
        rw [map_smul]
        exact (Submodule.span ℂ _).smul_mem c (ih hyJ)
  show Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ Mon)) φ x ∈
    (J n).restrictScalars ℂ
  rw [hJ n]
  exact hgoal

/-- Abstract cone-bulk lift (assessment 316 step 1): a bulk substitution `φ` on the
superpolynomial factor lifts to one continuous endomorphism of the degreewise completion
for arbitrary cone-bulk completion data, fixing the scalar tensor factor and acting by
the linear substitution on the canonical bulk generators. -/
private theorem bulkLinearSubstitutionGeneralLift {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {C : Type} [AddCommMonoid C]
    {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : BlowupCoefficientRings.ConeBulkCompletionData ℂ S GS C degC wt d)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k) :
    ∃ σ : (degreewiseBulkCoordinateCompletion data.quotData) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
          (degreewiseCompletionTopology data.quotData) σ ∧
      (∀ u : TensorProduct ℂ S (AddMonoidAlgebra ℂ C),
        σ (degreewiseCompletionCanonicalMap data.quotData
              (u ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) =
          degreewiseCompletionCanonicalMap data.quotData
            (u ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) ∧
      (∀ k : {k : ℕ // 0 < k},
        σ (degreewiseCompletionCanonicalMap data.quotData
            (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d k)) =
          bulkLinearSubstitution
            (fun k => degreewiseCompletionCanonicalMap data.quotData
              (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                natBulkGenerator ℂ d k)) j M k) := by
  let GB : TauCeti.InternalGrading ℂ (NatBulkSuperPolynomialAlgebra ℂ d) ℤ :=
    ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p),
     (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).2.1⟩
  have hGB : ∀ u : ℤ, GB.piece u ≤ (GB.piece u).comap φ.toLinearMap := by
    intro u
    apply iSup_le
    intro p
    intro y hy
    show φ y ∈ GB.piece u
    exact le_iSup (fun p => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p)) p
      (bulkLinearSubstitutionSuperPolyGraded j hj M hM φ hφ (u, p) y hy)
  have hgen : ∀ (w : ℤ)
      (x : TensorProduct ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))
        (NatBulkSuperPolynomialAlgebra ℂ d)), x ∈ data.grading w →
      Algebra.TensorProduct.map (AlgHom.id ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))) φ x ∈
        data.grading w := by
    intro w x hx
    let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ C) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ degC, AddMonoidAlgebra.gradeBy.isInternal degC⟩
    obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
    rw [hgrad_eq] at hx ⊢
    let GS_ig : TauCeti.InternalGrading ℂ S ℤ := ⟨GS, hS_int⟩
    let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap
        (Algebra.TensorProduct.map (AlgHom.id ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C)))
          φ).toLinearMap)
      (fun u₁ u₂ hu sm hsm b hb => ?_) hx
    change Algebra.TensorProduct.map (AlgHom.id ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))) φ
        (sm ⊗ₜ[ℂ] b) ∈ (GSM.tensorProduct GB).piece w
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hu]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm (hGB u₂ hb)
  have hgraded : ∀ (w : ℤ) (p : data.grading w),
      Algebra.TensorProduct.map (AlgHom.id ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))) φ p.1 ∈
        data.grading w :=
    fun w p => hgen w p.1 p.2
  have hJ : ∀ n, ((data.J n).restrictScalars ℂ) = Submodule.span ℂ
      {p | ∃ (s : S) (mm : AddMonoidAlgebra ℂ C) (b : NatBulkSuperPolynomialAlgebra ℂ d),
        p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
          (mm ∈ AddMonoidAlgebra.supported ℂ ℂ {a : C | ((n + 1 : ℕ) : ℝ) ≤ wt a} ∨
            b ∈ (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).1 n)} :=
    data.J_eq
  have hbound := bulkLinearSubstitutionRawJointBound wt j hj M hM φ hφ hJ
  obtain ⟨σ, hσcont, hinter⟩ := cofinalCompletionLiftContinuous data.quotData
    (Algebra.TensorProduct.map (AlgHom.id ℂ (TensorProduct ℂ S (AddMonoidAlgebra ℂ C))) φ)
    hgraded hbound
  refine ⟨σ, hσcont, ?_, ?_⟩
  · intro u
    rw [hinter _, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  · intro k
    rw [hinter _, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hφ k]
    by_cases hk : ∃ γ, j γ = k
    · obtain ⟨γ, rfl⟩ := hk
      rw [bulkLinearSubstitution_apply_of_mem _ _ _ hj γ,
        bulkLinearSubstitution_apply_of_mem _ _ _ hj γ]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul]
    · rw [bulkLinearSubstitution_apply_of_not_mem _ _ _ _ hk,
        bulkLinearSubstitution_apply_of_not_mem _ _ _ _ hk]

/-- Abstract cone-bulk lift with the superpolynomial substitution supplied: for arbitrary
cone-bulk completion data, the degree-preserving finite linear change of bulk coordinates
extends to one continuous endomorphism of the completion, fixing the scalar tensor factor
and acting by the linear substitution on the canonical bulk generators. The bulk
endomorphism `φ` is obtained inside this step, so callers pass only the completion data,
`j`, `M` and the degree-preserving hypothesis. -/
private theorem bulkLinearSubstitutionGeneralLiftExists {S : Type} [CommRing S]
    [Algebra ℂ S] {GS : ℤ → Submodule ℂ S} {C : Type} [AddCommMonoid C]
    {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : BlowupCoefficientRings.ConeBulkCompletionData ℂ S GS C degC wt d)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α)) :
    ∃ σ : (degreewiseBulkCoordinateCompletion data.quotData) →ₐ[ℂ]
        (degreewiseBulkCoordinateCompletion data.quotData),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
          (degreewiseCompletionTopology data.quotData) σ ∧
      (∀ u : TensorProduct ℂ S (AddMonoidAlgebra ℂ C),
        σ (degreewiseCompletionCanonicalMap data.quotData
              (u ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) =
          degreewiseCompletionCanonicalMap data.quotData
            (u ⊗ₜ[ℂ] (1 : NatBulkSuperPolynomialAlgebra ℂ d))) ∧
      (∀ k : {k : ℕ // 0 < k},
        σ (degreewiseCompletionCanonicalMap data.quotData
            (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
              natBulkGenerator ℂ d k)) =
          bulkLinearSubstitution
            (fun k => degreewiseCompletionCanonicalMap data.quotData
              (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
                natBulkGenerator ℂ d k)) j M k) := by
  obtain ⟨φ, hφ⟩ := bulkLinearSubstitutionSuperPolyMap j hj M hM
  exact bulkLinearSubstitutionGeneralLift data j hj M hM φ hφ

/-- Abstract tuple action for a bulk substitution: if an algebra endomorphism `σ` of `U`
fixes every `ι (u ⊗ 1)` and acts by the linear substitution `M` on the canonical bulk
generators `ι ((1 ⊗ 1) ⊗ b_k)`, then it fixes the images of `(z0 ⊗ 1) ⊗ 1`,
`(a0 ⊗ 1) ⊗ 1`, `(1 ⊗ [c]) ⊗ 1` and every Laurent scalar `(f ⊗ 1) ⊗ 1`, and its bulk
action is the stated linear substitution. Proved over abstract `S`, `U`, `ι`, `σ` so the
specialization to a concrete completion is a single application. -/
private theorem bulkLinearSubstitutionTupleAction {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    {S : Type} [CommRing S] [Algebra ℂ S] {U : Type} [Ring U] [Algebra ℂ U]
    (ι : ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d) →ₐ[ℂ] U)
    (σ : U →ₐ[ℂ] U)
    (hfix : ∀ u : S ⊗[ℂ] AddMonoidAlgebra ℂ C, σ (ι (u ⊗ₜ[ℂ] 1)) = ι (u ⊗ₜ[ℂ] 1))
    (hbulk : ∀ k : {k : ℕ // 0 < k},
      σ (ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) =
        bulkLinearSubstitution
          (fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) j M k)
    (z0 a0 : S) :
    σ (ι ((z0 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = ι ((z0 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) ∧
    σ (ι ((a0 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = ι ((a0 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) ∧
    (∀ cc, σ (ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single cc (1 : ℂ)) ⊗ₜ[ℂ] 1)) =
      ι (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single cc (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
    (∀ k : {k : ℕ // 0 < k},
      σ (ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) =
        bulkLinearSubstitution
          (fun k => ι (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) j M k) ∧
    ∀ f : S, σ (ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) = ι ((f ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) :=
  ⟨hfix _, hfix _, fun cc => hfix _, hbulk, fun f => hfix _⟩

section
open CategoryTheory

/-- An existential continuous endomorphism, together with the five generator and scalar
equations, transports across an identification of complex algebras. Laurent data stays
outside this argument. -/
private theorem bulkLinearSubstitutionExistentialTransport
    {X : AlgCat.{0} ℂ} {T : Type} [Ring T] [Algebra ℂ T] {Y C : Type}
    (τA : TopologicalSpace X) (τ : TopologicalSpace T)
    (g : X × X × (C → X) × ({k : ℕ // 0 < k} → X)) (s0 : Y → X)
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T) (s : Y → T)
    (h : X = AlgCat.of ℂ T ∧ HEq τ τA ∧ HEq z g.1 ∧ HEq a g.2.1 ∧
      HEq Q g.2.2.1 ∧ HEq b g.2.2.2)
    (hs : HEq s s0)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hsrc : let p := (g, s0)
      ∃ σ : X →ₐ[ℂ] X,
      @Continuous _ _ τA τA σ ∧
      σ p.1.1 = p.1.1 ∧ σ p.1.2.1 = p.1.2.1 ∧
      (∀ cc, σ (p.1.2.2.1 cc) = p.1.2.2.1 cc) ∧
      (∀ k, σ (p.1.2.2.2 k) = bulkLinearSubstitution p.1.2.2.2 j M k) ∧
      ∀ y, σ (p.2 y) = p.2 y) :
    ∃ σ : T →ₐ[ℂ] T,
      @Continuous _ _ τ τ σ ∧
      σ z = z ∧ σ a = a ∧
      (∀ cc, σ (Q cc) = Q cc) ∧
      (∀ k, σ (b k) = bulkLinearSubstitution b j M k) ∧
      ∀ y, σ (s y) = s y := by
  obtain ⟨hX, hτ, hz, ha, hQ, hb⟩ := h
  rcases g with ⟨z0, a0, Q0, b0⟩
  subst hX
  cases eq_of_heq hτ
  cases eq_of_heq hz
  cases eq_of_heq ha
  cases eq_of_heq hQ
  cases eq_of_heq hb
  cases eq_of_heq hs
  exact hsrc

end

/-- The degree-preserving bulk substitution on the degreewise completion, packaged on one
generator-and-scalar pair. The pair equality is an argument, so substituting it makes the
five action clauses the conclusion of `bulkLinearSubstitutionTupleAction`. -/
private theorem bulkLinearSubstitutionAbstractPairExists
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : BlowupCoefficientRings.ConeBulkCompletionData ℂ S GS C degC wt d)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (z0 a0 : S)
    (g : (degreewiseBulkCoordinateCompletion data.quotData) ×
        (degreewiseBulkCoordinateCompletion data.quotData) ×
        (C → degreewiseBulkCoordinateCompletion data.quotData) ×
        ({k : ℕ // 0 < k} → degreewiseBulkCoordinateCompletion data.quotData))
    (s0 : S → degreewiseBulkCoordinateCompletion data.quotData)
    (hp : (g, s0) =
      ((degreewiseCompletionCanonicalMap data.quotData
          (((z0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        degreewiseCompletionCanonicalMap data.quotData
          (((a0 ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)),
        fun c => degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] 1),
        fun k => degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)),
       fun f => degreewiseCompletionCanonicalMap data.quotData
         ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)))
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T) (s : S → T)
    (h : degreewiseBulkCoordinateCompletion data.quotData = AlgCat.of ℂ T ∧
      HEq (inferInstance : TopologicalSpace T) (degreewiseCompletionTopology data.quotData) ∧
      HEq z g.1 ∧ HEq a g.2.1 ∧ HEq Q g.2.2.1 ∧ HEq b g.2.2.2)
    (hs : HEq s s0) :
    ∃ σ : T →ₐ[ℂ] T, Continuous σ ∧ σ z = z ∧ σ a = a ∧
      (∀ cc, σ (Q cc) = Q cc) ∧
      (∀ k, σ (b k) = bulkLinearSubstitution b j M k) ∧
      ∀ y, σ (s y) = s y := by
  let q := data.quotData
  refine @bulkLinearSubstitutionExistentialTransport
    (degreewiseBulkCoordinateCompletion q) T _ _ S C
    (degreewiseCompletionTopology q) inferInstance g s0 z a Q b s h hs L j M ?_
  clear h hs
  rw [hp]
  obtain ⟨σ, hc, hf, hb⟩ := bulkLinearSubstitutionGeneralLiftExists data j hj M hM
  with_reducible_and_instances
    exact ⟨σ, hc, bulkLinearSubstitutionTupleAction (C := C) (d := d) j M
      (degreewiseCompletionCanonicalMap q) σ hf hb z0 a0⟩

/-- A degree-preserving finite linear change of bulk coordinates extends continuously to the
actual completed Laurent cone-and-bulk algebra, fixing every Laurent scalar. -/
private theorem bulkLinearSubstitutionContinuousExtension {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α)) :
    ∃ σ : T →ₐ[ℂ] T,
      IsConeBulkSubstitution (R := ℂ) z a Q b σ z a Q (bulkLinearSubstitution b j M) ∧
      IsLaurentScalarFixing T C d z a Q b σ := by
  obtain ⟨degA, hdegA, laur, hlaur, degC, wt, hwt, data, hdata, s, c, hc, hcoords, hsHEq,
    _hrefl, _hpar, _hzE, _hbD, _hcurve⟩ := ops.actual
  have hpres := hcoords
  obtain ⟨hX, hτ, hz0, ha0, hQ0, hb0⟩ := hpres
  have hlift := by
    with_reducible_and_instances
      exact @bulkLinearSubstitutionAbstractPairExists
        laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
        C _ degC wt d data L j hj M hM
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X))
        (laur.2.2.2.2.1.2.1 (LaurentPolynomial.T 1))
        (laurentConeBulkGenerators degA laur C degC wt d data)
        (laurentConeBulkScalar degA laur C degC wt d data)
        (laurentConeBulkGenerators_scalar_pair degA laur C degC wt d data)
        T inferInstance inferInstance inferInstance z a Q b s
        ⟨hX, hτ, hz0, ha0, hQ0, hb0⟩ hsHEq
  obtain ⟨σ, hcont, hz, ha, hQ, hb, hfix⟩ := hlift
  exact ⟨σ, ⟨hcont, hz, ha, hQ, hb⟩,
    isLaurentScalarFixing_intro (σ := σ) degA hdegA laur hlaur degC wt hwt
      data hdata s hcoords hsHEq hfix⟩


/-- A continuous endomorphism of a Hausdorff topological algebra that fixes a set `S`
pointwise fixes every element of the closure of the subalgebra generated by `S`: the
fixed points are a subalgebra (`Algebra.adjoin_le`) and a closed set (`isClosed_eq`). -/
private theorem eq_of_mem_closure_adjoin_of_forall_mem_eq {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] [T2Space T] (σ : T →ₐ[ℂ] T) (hσ : Continuous σ) (S : Set T)
    (hfix : ∀ y ∈ S, σ y = y) {x : T} (hx : x ∈ closure (Algebra.adjoin ℂ S : Set T)) :
    σ x = x := by
  let F : Subalgebra ℂ T :=
    { carrier := {y : T | σ y = y}
      mul_mem' := by
        intro a b ha hb
        have ha' : σ a = a := ha
        have hb' : σ b = b := hb
        show σ (a * b) = a * b
        rw [map_mul, ha', hb']
      one_mem' := by
        show σ (1 : T) = 1
        rw [map_one]
      add_mem' := by
        intro a b ha hb
        have ha' : σ a = a := ha
        have hb' : σ b = b := hb
        show σ (a + b) = a + b
        rw [map_add, ha', hb']
      zero_mem' := by
        show σ (0 : T) = 0
        rw [map_zero]
      algebraMap_mem' := fun r => by
        show σ (algebraMap ℂ T r) = algebraMap ℂ T r
        exact AlgHom.commutes σ r }
  have hle : Algebra.adjoin ℂ S ≤ F := Algebra.adjoin_le hfix
  have hsub : (Algebra.adjoin ℂ S : Set T) ⊆ {y : T | σ y = y} :=
    SetLike.coe_subset_coe.mpr hle
  exact closure_minimal hsub (isClosed_eq hσ continuous_id) hx

/-- Transport of the K2 unit `(1 - z^|degA2| a^2)^-1` across shared coordinates to K1:
there is `τ1` in the first Laurent completion with `τ1 * (1 - z^n a^2) = 1`.
Route: build the geometric series inverse in K2 via `exists_one_sub_zpow_asq_inv`,
read it in `T` as `s2 τ2`, reconstruct the same Laurent coefficients in K1 by the
prescribed-coefficients KEY (or coefficient transfer after matching degrees of the
generators `z, a` in `T`), and conclude the product identity by
`eq_zero_of_coefficient`. -/
private theorem exists_tau_one_sub_zpow_asq_eq_one_of_coordinates {T : Type} [Ring T]
    [Algebra ℂ T] [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (degA1 : ℤ) (hdegA1 : degA1 < 0)
    (laur1 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA1)
    (degC1 : C →+ ℤ) (wt1 : C →+ ℝ)
    (data1 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur1.1 laur1.2.1
      laur1.2.2.1 laur1.2.2.2.1 C inferInstance degC1 wt1 d)
    (degA2 : ℤ) (hdegA2 : degA2 < 0)
    (laur2 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA2)
    (degC2 : C →+ ℤ) (wt2 : C →+ ℝ)
    (data2 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur2.1 laur2.2.1
      laur2.2.2.1 laur2.2.2.2.1 C inferInstance degC2 wt2 d)
    (h1 : LaurentConeBulkCoordinatesOn degA1 laur1 C degC1 wt1 d data1
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (h2 : LaurentConeBulkCoordinatesOn degA2 laur2 C degC2 wt2 d data2
      (AlgCat.of ℂ T) inferInstance z a Q b) :
    letI : CommRing laur1.1 := laur1.2.1
    letI : Algebra ℂ laur1.1 := laur1.2.2.1
    ∃ τ1 : laur1.1,
      τ1 * (1 - laur1.presentation.polynomialMap
        (LaurentPolynomial.C (Polynomial.X ^ degA2.natAbs) * LaurentPolynomial.T 2)) = 1 := by
  let _ : CommRing laur1.1 := laur1.2.1
  let _ : Algebra ℂ laur1.1 := laur1.2.2.1
  let _ : CommRing laur2.1 := laur2.2.1
  let _ : Algebra ℂ laur2.1 := laur2.2.2.1
  obtain ⟨S₁, ψ₁, -, hz₁, ha₁, hψ₁, -⟩ :=
    exists_transported_laurentScalar degA1 laur1 degC1 wt1 data1 h1
  obtain ⟨S₂, -, -, hz₂, ha₂, -, -⟩ :=
    exists_transported_laurentScalar degA2 laur2 degC2 wt2 data2 h2
  exact exists_inv_one_sub_of_laurentScalar hdegA2 laur1.presentation laur2.presentation data1
    S₁ S₂ ψ₁ (laurentScalar_polynomialMap_eq _ _ S₁ S₂ (hz₁.trans hz₂.symm) (ha₁.trans ha₂.symm))
    hψ₁

/-- Two actual presentations of the same coordinates `(z, a, Q, b)` on `T` force the
Laurent degrees of `a` to agree. Route: the K2 unit `(1 - z^|degA2| a^2)^-1` transports
to the first scalar algebra; the constant Laurent coefficient and finite degree support
force `degA1 = degA2` (board #69743 step 1). -/
private theorem degA_eq_of_laurentConeBulkCoordinatesOn {T : Type} [Ring T]
    [Algebra ℂ T] [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (degA1 : ℤ) (hdegA1 : degA1 < 0)
    (laur1 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA1)
    (degC1 : C →+ ℤ) (wt1 : C →+ ℝ)
    (data1 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur1.1 laur1.2.1
      laur1.2.2.1 laur1.2.2.2.1 C inferInstance degC1 wt1 d)
    (degA2 : ℤ) (hdegA2 : degA2 < 0)
    (laur2 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA2)
    (degC2 : C →+ ℤ) (wt2 : C →+ ℝ)
    (data2 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur2.1 laur2.2.1
      laur2.2.2.1 laur2.2.2.2.1 C inferInstance degC2 wt2 d)
    (h1 : LaurentConeBulkCoordinatesOn degA1 laur1 C degC1 wt1 d data1
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (h2 : LaurentConeBulkCoordinatesOn degA2 laur2 C degC2 wt2 d data2
      (AlgCat.of ℂ T) inferInstance z a Q b) :
    degA1 = degA2 := by
  classical
  let n := degA2.natAbs
  have hnpos : 0 < n := Int.natAbs_pos.mpr (ne_of_lt hdegA2)
  letI : CommRing laur1.1 := laur1.2.1
  letI : Algebra ℂ laur1.1 := laur1.2.2.1
  obtain ⟨τ1, hτ1⟩ :=
    exists_tau_one_sub_zpow_asq_eq_one_of_coordinates degA1 hdegA1 laur1 degC1 wt1 data1
      degA2 hdegA2 laur2 degC2 wt2 data2 h1 h2
  have hdeg :=
    degA_eq_of_mul_one_sub_zpow_asq_eq_one hdegA1 laur1.presentation n hnpos τ1 hτ1
  -- `hdeg : degA1 = -n` and `degA2 = -n`
  have h2 : degA2 = -n := by
    simp only [n]
    omega
  omega

/-- Given two actual presentations (`LaurentConeBulkCoordinatesOn`) of the same coordinates
with the same negative Laurent degree (`degA1 < 0`, `degA2 < 0`, `degA1 = degA2`) and scalar
maps heterogeneously equal to the canonical `laurentConeBulkScalar` maps, the
scalar inclusions agree up to a coefficient-transfer map on the Laurent completions:
there is `τ : K1 → K2` with `s1 f = s2 (τ f)` for every `f`. Route: build `yhatAlg` by
`LaurentPolynomial.algHom_ext` on polyMap (board #69743 step 2), then show
`D(g) = yhatAlg g - s2(τ0 g)` vanishes by truncation, the monomial shift law, and
`coneBulkCoefficient_separation_abstract` (board #69743 step 3). -/
private theorem exists_scalar_eq_transfer_of_coordinates {T : Type} [Ring T]
    [Algebra ℂ T] [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (degA1 : ℤ) (degA2 : ℤ) (hdeg : degA1 = degA2) (hdegA1 : degA1 < 0) (hdegA2 : degA2 < 0)
    (laur1 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA1)
    (degC1 : C →+ ℤ) (wt1 : C →+ ℝ)
    (data1 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur1.1 laur1.2.1
      laur1.2.2.1 laur1.2.2.2.1 C inferInstance degC1 wt1 d)
    (laur2 : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA2)
    (degC2 : C →+ ℤ) (wt2 : C →+ ℝ)
    (data2 : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur2.1 laur2.2.1
      laur2.2.2.1 laur2.2.2.2.1 C inferInstance degC2 wt2 d)
    (s1 : laur1.1 → T) (s2 : laur2.1 → T)
    (h1 : LaurentConeBulkCoordinatesOn degA1 laur1 C degC1 wt1 d data1
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (h2 : LaurentConeBulkCoordinatesOn degA2 laur2 C degC2 wt2 d data2
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hs1 : HEq s1 (laurentConeBulkScalar degA1 laur1 C degC1 wt1 d data1))
    (hs2 : HEq s2 (laurentConeBulkScalar degA2 laur2 C degC2 wt2 d data2)) :
    ∃ τ : laur1.1 → laur2.1, ∀ f : laur1.1, s1 f = s2 (τ f) := by
  subst hdeg
  let _ : CommRing laur1.1 := laur1.2.1
  let _ : Algebra ℂ laur1.1 := laur1.2.2.1
  let _ : CommRing laur2.1 := laur2.2.1
  let _ : Algebra ℂ laur2.1 := laur2.2.2.1
  obtain ⟨S₁, -, hS₁, hz₁, ha₁, -, -⟩ :=
    exists_transported_laurentScalar degA1 laur1 degC1 wt1 data1 h1
  obtain ⟨S₂, ψ₂, hS₂, hz₂, ha₂, hψ₂, hinj⟩ :=
    exists_transported_laurentScalar degA1 laur2 degC2 wt2 data2 h2
  obtain ⟨τ, hτ⟩ := exists_transfer_of_laurentScalar hdegA1 laur1.presentation
    laur2.presentation data2 S₁ S₂ ψ₂
    (laurentScalar_polynomialMap_eq _ _ S₁ S₂ (hz₁.trans hz₂.symm) (ha₁.trans ha₂.symm)) hψ₂ hinj
  exact ⟨τ, fun f => (hS₁ s1 hs1 f).trans ((hτ f).trans (hS₂ s2 hs2 (τ f)).symm)⟩

/-- The scalar inclusion of one actual presentation is fixed by a Laurent-scalar-fixing
endomorphism: `IsLaurentScalarFixing` presents `T` with (possibly other) completion data and
a scalar map `s₂` that `σ` fixes, while `s` is the scalar map of the given presentation of
`T` as the actual completion, with the same coordinates `z, a, Q, b`. Both scalar maps are
(heterogeneously) the canonical scalar map `f ↦ (f ⊗ 1) ⊗ 1` of their completions, so they
have the same range in `T`: an element of either range is determined in `T` by its Laurent
coefficients of `z^j a^k`, and those coefficients, hence the value in `T`, are the same for
the two inclusions. Therefore `σ`, which fixes every value of `s₂`, fixes every value of
`s`. -/
private theorem sigma_actualScalar_eq_of_isLaurentScalarFixing {T : Type} [Ring T]
    [Algebra ℂ T] [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (σ : T →ₐ[ℂ] T) (hK : IsLaurentScalarFixing T C d z a Q b σ)
    (degA : ℤ) (hdegA : degA < 0)
    (laur : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data)) :
    ∀ f : laur.1, σ (s f) = s f := by
  intro f
  obtain ⟨degA2, hdegA2, laur2, _hlaur2, degC2, wt2, _hwt2, data2, _hdata2, s2,
      hcoords2, hscalar2, hfix2⟩ := (isLaurentScalarFixing_iff).mp hK
  have hdeg : degA = degA2 :=
    degA_eq_of_laurentConeBulkCoordinatesOn degA hdegA laur degC wt data
      degA2 hdegA2 laur2 degC2 wt2 data2 hcoords hcoords2
  obtain ⟨τ, hτ⟩ :=
    exists_scalar_eq_transfer_of_coordinates degA degA2 hdeg hdegA hdegA2
      laur degC wt data laur2 degC2 wt2 data2 s s2 hcoords hcoords2 hscalar hscalar2
  rw [hτ f, hfix2]

/-- Every element annihilated by all bulk derivatives lies in the closure of the subalgebra
generated by the Laurent scalars of an actual presentation and the curve coordinates: the operator
`b_k ∂_k` multiplies the coefficient at a bulk monomial by the exponent of `b_k`, so all
coefficients at nonconstant bulk monomials vanish, and the element is a limit of polynomials which
are constant in the bulk variables. -/
private theorem mem_closure_adjoin_actualScalar_curve_of_forall_bulkDerivative_eq_zero
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (degA : ℤ) (laur : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data))
    (hbulk : ∀ (l : {k : ℕ // 0 < k}) (f : laur.1), ops.bulkDerivative l (s f) = 0)
    (x : T) (hx : ∀ k, ops.bulkDerivative k x = 0) :
    x ∈ closure (Algebra.adjoin ℂ (Set.range s ∪ Set.range Q) : Set T) := by
  exact mem_closure_adjoin_of_forall_derivative_eq_zero degA laur degC wt data s hcoords hscalar
    ops.parity ops.bulkDerivative ops.bulkDerivative_continuous ops.bulkDerivative_mul hbulk
    ops.bulkDerivative_Q ops.bulkDerivative_b ops.parity_b x hx

/-- A continuous substitution of the bulk coordinates that also fixes every Laurent scalar
fixes every element annihilated by all bulk derivatives on the actual completed Laurent
cone-and-bulk algebra. -/
private theorem bulkDerivativeKernelFixed {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) (σ : T →ₐ[ℂ] T)
    {b' : {k : ℕ // 0 < k} → T}
    (hσ : IsConeBulkSubstitution (R := ℂ) z a Q b σ z a Q b')
    (hK : IsLaurentScalarFixing T C d z a Q b σ) :
    ∀ x : T, (∀ k, ops.bulkDerivative k x = 0) → σ x = x := by
  intro x hx
  obtain ⟨degA, hdegA, laur, -, degC, wt, -, data, -, s, -, -,
    hcoords, hscalar, -, -, -, hbulkDerivative, -⟩ := ops.actual
  obtain ⟨hσcont, -, -, hσQ, -⟩ := hσ
  letI : T2Space T :=
    bulkFreeSubstitutionActualT2 data.quotData hcoords.1 hcoords.2.1
  refine eq_of_mem_closure_adjoin_of_forall_mem_eq σ hσcont
    (Set.range s ∪ Set.range Q) ?_ ?_
  · intro y hy
    rcases hy with ⟨f, rfl⟩ | ⟨cc, rfl⟩
    · exact sigma_actualScalar_eq_of_isLaurentScalarFixing σ hK degA hdegA laur degC wt data s
        hcoords hscalar f
    · exact hσQ cc
  · exact mem_closure_adjoin_actualScalar_curve_of_forall_bulkDerivative_eq_zero ops degA
      laur degC wt data s hcoords hscalar hbulkDerivative x hx

/-- On an algebra with coefficient operators `ops` (for the master algebra `𝔸`: the actual
completion `ℂ[z]((a))[[Q_W, b]]`), every linear substitution of finitely many bulk coordinates
`b_(j β) ↦ ∑_α M β α • b_(j α)` (other `b_k` fixed) by a complex matrix `M` that preserves the
bulk degrees (`M β α ≠ 0 → d (j β) = d (j α)`) is realized by a bulk-free substitution. -/
@[blueprint "bulk_free_substitution_exists"]
theorem isBulkFreeSubstitution_linear_exists {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) {L : ℕ}
    (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α)) :
    ∃ σ : T →ₐ[ℂ] T, IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M) := by
  obtain ⟨σ, hcone, hK⟩ := bulkLinearSubstitutionContinuousExtension ops j hj M hM
  have hfixed : ∀ x : T, (∀ k, ops.bulkDerivative k x = 0) → σ x = x :=
    bulkDerivativeKernelFixed ops σ hcone hK
  exact ⟨σ, hcone, hfixed⟩

/-- A bulk-free substitution fixes the Laurent scalars of every actual presentation of the
completed Laurent cone-and-bulk algebra with the given coordinates. -/
theorem IsBulkFreeSubstitution.actualScalar_eq {T : Type} [Ring T] [Algebra ℂ T]
    [TopologicalSpace T] {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    {ops : LaurentConeBulkOperators T C d z a Q b} {σ : T →ₐ[ℂ] T}
    {b' : {k : ℕ // 0 < k} → T} (hσ : IsBulkFreeSubstitution ops σ b')
    (degA : ℤ) (hdegA : degA < 0)
    (laur : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (s : laur.1 → T)
    (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b)
    (hscalar : HEq s (laurentConeBulkScalar degA laur C degC wt d data)) (f : laur.1) :
    σ (s f) = s f := by
  obtain ⟨degA', hdegA', laur', hlaur', degC', wt', hwt', data', hdata', s', -, -,
    hcoords', hscalar', -, -, -, hbulk, -⟩ := ops.actual
  exact sigma_actualScalar_eq_of_isLaurentScalarFixing σ
    (isLaurentScalarFixing_intro degA' hdegA' laur' hlaur' degC' wt' hwt' data' hdata' s'
      hcoords' hscalar' fun f' => hσ.2 (s' f') fun k => hbulk k f')
    degA hdegA laur degC wt data s hcoords hscalar f

end HodgeAtoms
