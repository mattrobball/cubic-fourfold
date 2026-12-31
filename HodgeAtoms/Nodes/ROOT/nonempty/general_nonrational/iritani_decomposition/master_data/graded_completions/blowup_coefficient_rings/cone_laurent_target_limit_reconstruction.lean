module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- Linear reconstruction of a target quotient-tower limit element from prescribed graded scalar
coordinates at curve and bulk positions. -/
@[blueprint "cone_laurent_target_limit_reconstruction"]
theorem coneLaurentTargetLimitReconstruction
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (V : Type) [AddCommGroup V] [Module R V] (w : ℤ)
    (c : ∀ (q : M_tgt) (mb : BulkIndex[d]),
      V →ₗ[R] GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) :
    ∃ f : V →ₗ[R] (tgt.quotData.quotientTower w).lim,
      ∀ (N : ℕ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
            (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        ∀ (v : V) (a : tgt.grading w),
          (tgt.quotData.quotientTowerLimEquiv w (f v)).1 N =
            @Submodule.Quotient.mk R (tgt.grading w) _
              (@Submodule.addCommGroup R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w))
              (@Submodule.module R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)) _ a →
          coneTensorCoefficient (S := S) d q mb a.1 =
            ((c q mb v : GS (w - degTgt q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) := by
  classical
  letI : AddCommGroup (tgt.grading w) :=
    @Submodule.addCommGroup R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)
  letI : Module R (tgt.grading w) :=
    @Submodule.module R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)
  let B : Module.Basis BulkIndex[d] R BulkPoly[R, d] :=
    (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
      (Finsupp.basisSingleOne (R := R) (ι := OddIdx[d])).ExteriorAlgebra
  obtain ⟨hS_int, hgrade⟩ := tgt.grading_eq
  have hfinB : ∀ N : ℕ, {mb : BulkIndex[d] | (∀ a : EvenIdx[d],
      (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)}.Finite := by
    intro N
    exact (superPolyBulkFiltration R d).2.2.2.2.2.2.2.1 N
  let T : ℕ → Finset (M_tgt × BulkIndex[d]) := fun N =>
    ((hfin_tgt ((N + 1 : ℕ) : ℝ)).prod (hfinB N)).toFinset
  have hT : ∀ (N : ℕ) (α : M_tgt × BulkIndex[d]), α ∈ T N ↔
      wtTgt α.1 < ((N + 1 : ℕ) : ℝ) ∧ ((∀ a : EvenIdx[d],
        (a.1.1 ≤ N + 1 → α.2.1 a < N + 1) ∧ (N + 1 < a.1.1 → α.2.1 a = 0)) ∧
        (∀ a ∈ α.2.2, a.1.1 ≤ N + 1 ∧ 0 < N)) := by
    intro N α
    show α ∈ ((hfin_tgt ((N + 1 : ℕ) : ℝ)).prod (hfinB N)).toFinset ↔ _
    simp [Set.Finite.mem_toFinset]
  have hmem_grade : ∀ (q : M_tgt) (mb : BulkIndex[d]) (s : S),
      s ∈ GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) →
      ((s ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) ∈ tgt.grading w := by
    intro q mb s hs
    have hinner : (s ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ∈
        (TauCeti.InternalGrading.tensorProduct ⟨GS, hS_int⟩
          ⟨AddMonoidAlgebra.gradeBy R (degTgt : M_tgt → ℤ),
            AddMonoidAlgebra.gradeBy.isInternal degTgt⟩).piece
          ((w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) + degTgt q) :=
      TauCeti.InternalGrading.tmul_mem_tensorProduct _ _ hs
        (AddMonoidAlgebra.single_mem_gradeBy (degTgt : M_tgt → ℤ) q (1 : R))
    have hbulk : B mb ∈ ⨆ p : ZMod 2,
        CountableSuperPolynomialAlgebra.homogeneousComponent R d
          ((CountableSuperPolynomialAlgebra.monomialBidegree d mb).1, p) :=
      Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨mb, rfl, rfl⟩)
    rw [hgrade]
    have e : (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) + degTgt q +
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w := by ring
    rw [← e]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct _ _ hinner hbulk
  have hcoef_pure : ∀ (q0 : M_tgt) (mb0 : BulkIndex[d]) (q : M_tgt) (mb : BulkIndex[d])
      (s : S),
      coneTensorCoefficient (S := S) d q0 mb0
          ((s ⊗ₜ[R] AddMonoidAlgebra.single q (1 : R)) ⊗ₜ[R] B mb) =
        if (q0, mb0) = (q, mb) then s else 0 := by
    intro q0 mb0 q mb s
    rw [coneTensorCoefficient_tmul]
    change (B.repr (B mb) mb0) • ((AddMonoidAlgebra.single q (1 : R)).coeff q0 • s) = _
    by_cases h1 : q0 = q <;> by_cases h2 : mb0 = mb <;>
      simp [Module.Basis.repr_self, AddMonoidAlgebra.coeff_single, h1, h2]
  have hcoef_zero_of_mem : ∀ (N : ℕ) (x : ConePoly[R, S, M_tgt, d]),
      x ∈ tgt.J N → ∀ (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
            (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        coneTensorCoefficient (S := S) d q mb x = 0 := by
    intro N x hx q mb hq hs
    have hx' : x ∈ (tgt.J N).restrictScalars R := hx
    rw [tgt.J_eq N] at hx'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
      (fun r _ _ h => by rw [map_smul, h, smul_zero]) hx'
    rintro _ ⟨s, m, b, rfl, hm | hB⟩
    · have hm0 : m.coeff q = 0 := by
        by_contra hn
        exact (not_le_of_gt hq) (AddMonoidAlgebra.mem_supported.mp hm
          (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hn)))
      rw [coneTensorCoefficient_tmul, hm0, zero_smul, smul_zero]
    · have hb0 := ((superPolyBulkFiltration R d).2.2.2.2.2.2.2.2 N b).mp hB mb hs
      rw [coneTensorCoefficient_tmul, hb0, zero_smul]
  let termMap : ∀ α : M_tgt × BulkIndex[d], V →ₗ[R] ConePoly[R, S, M_tgt, d] := fun α =>
    ((TensorProduct.mk R (S ⊗[R] AddMonoidAlgebra R M_tgt) BulkPoly[R, d]).flip
      (B α.2)).comp
      (((TensorProduct.mk R S (AddMonoidAlgebra R M_tgt)).flip
        (AddMonoidAlgebra.single α.1 (1 : R))).comp
        ((GS (w - degTgt α.1 -
          (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1)).subtype.comp
          (c α.1 α.2)))
  have htermMap_apply : ∀ (α : M_tgt × BulkIndex[d]) (v : V),
      termMap α v = (((c α.1 α.2 v : GS (w - degTgt α.1 -
          (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1)) : S) ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] B α.2 := by
    intro α v
    rfl
  let sumMap : ℕ → V →ₗ[R] ConePoly[R, S, M_tgt, d] := fun N =>
    ∑ α ∈ T N, termMap α
  have hsumMap_apply : ∀ (N : ℕ) (v : V), sumMap N v =
      ∑ α ∈ T N, (((c α.1 α.2 v : GS (w - degTgt α.1 -
          (CountableSuperPolynomialAlgebra.monomialBidegree d α.2).1)) : S) ⊗ₜ[R]
        AddMonoidAlgebra.single α.1 (1 : R)) ⊗ₜ[R] B α.2 := by
    intro N v
    show (∑ α ∈ T N, termMap α) v = _
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun α _ => htermMap_apply α v
  have hcoef_sum : ∀ (N : ℕ) (v : V) (q : M_tgt) (mb : BulkIndex[d]),
      wtTgt q < ((N + 1 : ℕ) : ℝ) →
      ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      coneTensorCoefficient (S := S) d q mb (sumMap N v) =
        ((c q mb v : GS (w - degTgt q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) := by
    intro N v q mb hq hs
    rw [hsumMap_apply, map_sum]
    have hmem : (q, mb) ∈ T N := (hT N (q, mb)).mpr ⟨hq, hs⟩
    rw [Finset.sum_eq_single_of_mem (q, mb) hmem (fun α _ hne => ?_)]
    · rw [hcoef_pure q mb q mb, if_pos rfl]
    · have hne' : ¬ (q, mb) = (α.1, α.2) := by
        intro h
        apply hne
        exact Prod.ext (congrArg Prod.fst h.symm) (congrArg Prod.snd h.symm)
      rw [hcoef_pure, if_neg hne']
  have hsum_mem : ∀ (N : ℕ) (v : V), sumMap N v ∈ tgt.grading w := by
    intro N v
    rw [hsumMap_apply]
    apply Submodule.sum_mem
    intro α _
    exact hmem_grade α.1 α.2 _ (c α.1 α.2 v).2
  have hdiffJ : ∀ (n : ℕ) (v : V), sumMap (n + 1) v - sumMap n v ∈ tgt.J n := by
    intro n v
    apply mem_level_of_coneTensorCoefficient_eq_zero tgt n
    intro q mb hq hs
    have hq' : wtTgt q < (((n + 1) + 1 : ℕ) : ℝ) :=
      lt_trans hq (by exact_mod_cast Nat.lt_succ_self (n + 1))
    have hs' : ((∀ a : EvenIdx[d], (a.1.1 ≤ (n + 1) + 1 → mb.1 a < (n + 1) + 1) ∧
        ((n + 1) + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ (n + 1) + 1 ∧ 0 < n + 1)) := by
      constructor
      · intro a
        constructor
        · intro ha
          by_cases hle : a.1.1 ≤ n + 1
          · have h1 := (hs.1 a).1 hle
            omega
          · have h0 := (hs.1 a).2 (by omega)
            omega
        · intro ha
          exact (hs.1 a).2 (by omega)
      · intro a ha
        obtain ⟨h1, h2⟩ := hs.2 a ha
        exact ⟨by omega, by omega⟩
    rw [map_sub, hcoef_sum (n + 1) v q mb hq' hs', hcoef_sum n v q mb hq hs, sub_self]
  let repMap : ℕ → V →ₗ[R] (tgt.grading w) := fun N =>
    (sumMap N).codRestrict (tgt.grading w) (hsum_mem N)
  have hrep_coe : ∀ (N : ℕ) (v : V),
      ((repMap N v : tgt.grading w) : ConePoly[R, S, M_tgt, d]) = sumMap N v :=
    fun N v => rfl
  let Kt : ℕ → Submodule R (tgt.grading w) := fun n =>
    ((tgt.J n).restrictScalars R).comap (tgt.grading w).subtype
  have hKt : Antitone Kt := tgt.quotData.kernel_antitone w
  have hprobe : (tgt.quotData.quotientTower w) =
      TauCeti.ModuleTower.quotients Kt hKt := rfl
  let F : TauCeti.ModuleTower R := TauCeti.ModuleTower.quotients Kt hKt
  let θ : ∀ N : ℕ, V →ₗ[R]
      (TauCeti.ModuleTower.quotients Kt hKt).obj (Opposite.op N) := fun N =>
    (TauCeti.ModuleTower.quotientsπ Kt hKt N).comp (repMap N)
  have hθ_apply : ∀ (N : ℕ) (v : V),
      θ N v = TauCeti.ModuleTower.quotientsπ Kt hKt N (repMap N v) :=
    fun N v => rfl
  have hcomp : ∀ n : ℕ, F.transition n ∘ₗ θ (n + 1) = θ n := by
    intro n
    ext v
    show (TauCeti.ModuleTower.quotients Kt hKt).transition n (θ (n + 1) v) = θ n v
    rw [hθ_apply, hθ_apply, TauCeti.ModuleTower.transition_quotientsπ,
      TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
    exact hdiffJ n v
  have hcomp' : ∀ n : ℕ,
      (tgt.quotData.quotientTower w).transition n ∘ₗ θ (n + 1) = θ n := hcomp
  refine ⟨(tgt.quotData.quotientTower w).limLift θ hcomp', ?_⟩
  intro N q mb hq hs v a ha
  have hcoord : (tgt.quotData.quotientTowerLimEquiv w
      ((tgt.quotData.quotientTower w).limLift θ hcomp' v)).1 N =
      @Submodule.Quotient.mk R (tgt.grading w) _
        (@Submodule.addCommGroup R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w))
        (@Submodule.module R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)) _ (repMap N v) := by
    rw [HodgeAtoms.QuotientComponentProductData.quotientTowerLimEquiv_apply]
    show TauCeti.ModuleTower.quotientsObjEquiv Kt hKt N
        (((tgt.quotData.quotientTower w).limLift θ hcomp' v).1 N) = _
    have hcoe : (((tgt.quotData.quotientTower w).limLift θ hcomp' v).1 N) = θ N v :=
      (tgt.quotData.quotientTower w).coe_limLift_apply θ hcomp' v N
    rw [hcoe, hθ_apply, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  have hmemKt : repMap N v - a ∈ Kt N := by
    rw [← TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff Kt hKt]
    apply (TauCeti.ModuleTower.quotientsObjEquiv Kt hKt N).injective
    rw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ,
      TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ, ← ha, ← hcoord]
  have hdiff : (repMap N v).1 - a.1 ∈ tgt.J N := hmemKt
  have hrepcoeff : coneTensorCoefficient (S := S) d q mb (repMap N v).1 =
      ((c q mb v : GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) :=
    hcoef_sum N v q mb hq hs
  have hzero : coneTensorCoefficient (S := S) d q mb ((repMap N v).1 - a.1) = 0 :=
    hcoef_zero_of_mem N _ hdiff q mb hq hs
  rw [map_sub, hrepcoeff, sub_eq_zero] at hzero
  exact hzero.symm

end HodgeAtoms.BlowupCoefficientRings
