module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_component
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  [ContinuousSMul (Bool → ℂˣ) Y]
  (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)
  [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (TopCat.of Y) j : Type)]

/--cast of a class along a self-equality of degrees is the class. -/
theorem cast_stageCoh_self {a : ℕ} (x : stageCoh (TopCat.of Y) a) (h : a = a) :
    cast (congrArg (stageCoh (TopCat.of Y)) h) x = x :=
  rfl

/-- Exponent pairs below a degree bound `k ≤ 2n` do not see the stage bound. -/
def stageIndexEquivOfLe {n m k : ℕ} (h : n ≤ m) (hk : k ≤ 2 * n) :
    stageIndex m k ≃ stageIndex n k where
  toFun p := ⟨p.1, by have h2 := p.2.2.2; omega, by have h2 := p.2.2.2; omega, p.2.2.2⟩
  invFun p := ⟨p.1, p.2.1.trans h, p.2.2.1.trans h, p.2.2.2⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

/-- Reindexing stage Künneth summands between two stages above the degree bound. -/
def stageIndexCongrEquiv {n m k : ℕ} (h : n ≤ m) (hk : k ≤ 2 * n) :
    DirectSum (stageIndex m k)
        (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) ≃ₗ[ℂ]
      DirectSum (stageIndex n k)
        (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) :=
  DirectSum.lequivCongrLeft ℂ
    (M := fun p : stageIndex m k => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2))
    (stageIndexEquivOfLe h hk)

theorem stageIndexCongrEquiv_of {n m k : ℕ} (h : n ≤ m) (hk : k ≤ 2 * n)
    (p : stageIndex m k) (a : stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) :
    stageIndexCongrEquiv Y h hk (DirectSum.of _ p a) =
      DirectSum.of _ (⟨p.1, by have h2 := p.2.2.2; omega,
        by have h2 := p.2.2.2; omega, p.2.2.2⟩ : stageIndex n k) a := by
  ext q
  show (DirectSum.lequivCongrLeft ℂ
      (M := fun p : stageIndex m k => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2))
      (stageIndexEquivOfLe h hk) (DirectSum.of _ p a)) q = _
  rw [DirectSum.lequivCongrLeft_apply]
  by_cases hq : (stageIndexEquivOfLe h hk).symm q = p
  · subst hq
    rw [DirectSum.of_eq_same]
    apply Eq.symm
    apply DirectSum.of_eq_same
  · have hq2 : q ≠ (⟨p.1, by have h2 := p.2.2.2; omega,
        by have h2 := p.2.2.2; omega, p.2.2.2⟩ : stageIndex n k) := by
      intro hqq
      apply hq
      have h1 : (stageIndexEquivOfLe h hk).symm q =
          (stageIndexEquivOfLe h hk).symm
            (⟨p.1, by have h2 := p.2.2.2; omega,
              by have h2 := p.2.2.2; omega, p.2.2.2⟩ : stageIndex n k) :=
        congrArg _ hqq
      exact h1.trans (Subtype.ext rfl)
    rw [DirectSum.of_eq_of_ne _ _ _ hq, DirectSum.of_eq_of_ne _ _ _ hq2] <;> rfl

/-- Restriction of stage Künneth decompositions is compatible with reindexing
when the degree is at most twice the smaller stage. -/
theorem incl_pullback_stageKunnethEquiv {n m k : ℕ} (h : n ≤ m) (hk : k ≤ 2 * n)
    (s : DirectSum (stageIndex m k)
      (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2))) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y h) k).hom
        (stageKunnethEquiv Y htrivial m k s) =
      stageKunnethEquiv Y htrivial n k (stageIndexCongrEquiv Y h hk s) := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | of p a =>
    rw [stageKunnethEquiv_incl_pullback Y htrivial h k p a, stageIndexCongrEquiv_of,
      dif_pos ⟨by have h2 := p.2.2.2; omega, by have h2 := p.2.2.2; omega⟩]
  | add s₁ s₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- The homogeneous degree-`k` part of a Borel class, as a Borel class. -/
def degreePart (x : torusBorelCohomology Bool Y) (k : ℕ) :
    torusBorelCohomology Bool Y :=
  ⟨fun n => DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) k
      ((x.val n) k), by
    rw [mem_torusBorelCohomology_iff]
    refine ⟨fun n m hnm => ?_, k, fun n j hj => ?_⟩
    · ext j
      rw [Stack.ordinaryCohomologyPullback_apply]
      by_cases hjk : j = k
      · rw [hjk, DirectSum.of_eq_same, DirectSum.of_eq_same]
        have hc := congrArg (fun z => z k)
          (torusBorelCohomology_pullback_inclusion x hnm)
        rw [Stack.ordinaryCohomologyPullback_apply] at hc
        exact hc
      · rw [DirectSum.of_eq_of_ne _ _ _ hjk, map_zero, DirectSum.of_eq_of_ne _ _ _ hjk]
    · by_cases hjk : j = k
      · exfalso
        omega
      · exact DirectSum.of_eq_of_ne _ _ _ hjk⟩

theorem degreePart_val (x : torusBorelCohomology Bool Y) (k n : ℕ) :
    (degreePart Y x k).val n =
      DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) k
        ((x.val n) k) := by
  rfl

theorem sum_degreePart (x : torusBorelCohomology Bool Y) (N : ℕ)
    (hN : ∀ n k : ℕ, N < k → ((x.val n) k) = 0) :
    ∑ k ∈ Finset.range (N + 1), degreePart Y x k = x := by
  classical
  have hcoe : (∑ k ∈ Finset.range (N + 1), degreePart Y x k).val =
      ∑ k ∈ Finset.range (N + 1), (degreePart Y x k).val :=
    map_sum (Subalgebra.val (torusBorelCohomology Bool Y)) _ _
  apply Subtype.ext
  funext n
  rw [hcoe, Finset.sum_apply]
  have hterm : (∑ k ∈ Finset.range (N + 1), (degreePart Y x k).val n) =
      ∑ k ∈ Finset.range (N + 1),
        DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t) k
          ((x.val n) k) :=
    Finset.sum_congr rfl fun k _ => degreePart_val Y x k n
  rw [hterm]
  have hsupp : (x.val n).support ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [DFinsupp.mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra hlt
    exact hk (hN n k (by omega))
  have hsum := DFinsupp.sum_of_support_subset hsupp
    (g := fun k a => DirectSum.of
      (fun t => stageCoh (torusBorelApproximation Bool Y n) t) k a)
    (fun k _ => DFinsupp.single_zero k)
  rw [← hsum]
  exact DFinsupp.sum_single

/-- Every homogeneous degree part of a Borel class is in the range of the
tensor map. -/
theorem exists_tensorMapC_degreePart (x : torusBorelCohomology Bool Y) (k : ℕ) :
    ∃ t : MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ,
      trivialTorusBorelTensorMapC Y htrivial t = degreePart Y x k := by
  classical
  choose E hE using fun p : stageIndex k k =>
    rationalTensorComplexEquiv_exists Y
      (inferInstance : ∀ j, Module.Finite ℚ
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of Y) j))
      (k - 2 * p.1.1 - 2 * p.1.2)
  set s := (stageKunnethEquiv Y htrivial k k).symm ((x.val k) k) with hs
  have hEk : stageKunnethEquiv Y htrivial k k s = (x.val k) k := by
    rw [hs, LinearEquiv.apply_symm_apply]
  have hsupp : s = ∑ p ∈ s.support, DirectSum.of _ p (s p) := by
    have h1 := DFinsupp.sum_of_support_subset (Finset.Subset.refl s.support)
      (g := fun p a => DirectSum.of _ p a) (fun p _ => DFinsupp.single_zero p)
    rw [← h1]
    exact DFinsupp.sum_single.symm
  refine ⟨∑ p ∈ s.support, groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
    ((E p).symm (s p)), ?_⟩
  have hcomp : ∀ (m k' : ℕ),
      ((trivialTorusBorelTensorMapC Y htrivial
        (∑ p ∈ s.support, groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
          ((E p).symm (s p)))).val m) k' =
        ∑ p ∈ s.support, ((trivialTorusBorelTensorMapC Y htrivial
          (groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
            ((E p).symm (s p)))).val m) k' := by
    intro m k'
    have hcoe : (∑ p ∈ s.support, trivialTorusBorelTensorMapC Y htrivial
          (groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
            ((E p).symm (s p)))).val =
        ∑ p ∈ s.support, (trivialTorusBorelTensorMapC Y htrivial
          (groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
            ((E p).symm (s p)))).val :=
      map_sum (Subalgebra.val (torusBorelCohomology Bool Y)) _ _
    rw [map_sum, hcoe, Finset.sum_apply, DFinsupp.finsetSum_apply]
  apply Subtype.ext
  funext m
  ext k'
  rw [hcomp, degreePart_val]
  by_cases hk' : k' = k
  · rw [hk']
    have hterm : ∀ p ∈ s.support,
        ((trivialTorusBorelTensorMapC Y htrivial
          (groupTerm Y p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
            ((E p).symm (s p)))).val m) k =
          if hpm : p.1.1 ≤ m ∧ p.1.2 ≤ m then
            stageKunnethEquiv Y htrivial m k
              (DirectSum.of _ (⟨p.1, hpm.1, hpm.2, p.2.2.2⟩ : stageIndex m k) (s p))
          else 0 := by
      intro p _
      rw [groupTerm_component_tot Y htrivial p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
        m k (E p) (hE p) ((E p).symm (s p))]
      by_cases hpm : p.1.1 ≤ m ∧ p.1.2 ≤ m
      · have hcond : 2 * p.1.1 + 2 * p.1.2 + (k - 2 * p.1.1 - 2 * p.1.2) = k ∧
            p.1.1 ≤ m ∧ p.1.2 ≤ m :=
          ⟨by have h2 := p.2.2.2; omega, hpm⟩
        rw [dif_pos hcond, dif_pos hpm, LinearEquiv.apply_symm_apply,
          cast_stageCoh_self (Y := Y) (h := rfl)]
      · have hcond : ¬(2 * p.1.1 + 2 * p.1.2 + (k - 2 * p.1.1 - 2 * p.1.2) = k ∧
            p.1.1 ≤ m ∧ p.1.2 ≤ m) :=
          fun h => hpm ⟨h.2.1, h.2.2⟩
        rw [dif_neg hcond, dif_neg hpm]
    rw [Finset.sum_congr rfl hterm, DirectSum.of_eq_same]
    by_cases hmk : k ≤ m
    · have hk2 : k ≤ 2 * k := by omega
      have hcong : stageIndexCongrEquiv Y hmk hk2
            ((stageKunnethEquiv Y htrivial m k).symm ((x.val m) k)) = s := by
        apply (stageKunnethEquiv Y htrivial k k).toEquiv.injective
        show stageKunnethEquiv Y htrivial k k (stageIndexCongrEquiv Y hmk hk2
            ((stageKunnethEquiv Y htrivial m k).symm ((x.val m) k))) =
          stageKunnethEquiv Y htrivial k k s
        rw [← incl_pullback_stageKunnethEquiv Y htrivial hmk hk2
          ((stageKunnethEquiv Y htrivial m k).symm ((x.val m) k)),
          LinearEquiv.apply_symm_apply, hEk]
        have hc := congrArg (fun z => z k)
          (torusBorelCohomology_pullback_inclusion x hmk)
        rw [Stack.ordinaryCohomologyPullback_apply] at hc
        exact hc
      have hsm : (stageKunnethEquiv Y htrivial m k).symm ((x.val m) k) =
          (stageIndexCongrEquiv Y hmk hk2).symm s := by
        rw [← hcong, LinearEquiv.symm_apply_apply]
      have hcongsymm : (stageIndexCongrEquiv Y hmk hk2).symm s =
          ∑ p ∈ s.support, DirectSum.of _ (⟨p.1, le_trans p.2.1 hmk,
            le_trans p.2.2.1 hmk, p.2.2.2⟩ : stageIndex m k) (s p) := by
        conv_lhs => rw [hsupp]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro p _
        have h1 : stageIndexCongrEquiv Y hmk hk2
              (DirectSum.of _ (⟨p.1, le_trans p.2.1 hmk,
                le_trans p.2.2.1 hmk, p.2.2.2⟩ : stageIndex m k) (s p)) =
            DirectSum.of _ p (s p) := by
          rw [stageIndexCongrEquiv_of]
        apply (stageIndexCongrEquiv Y hmk hk2).toEquiv.injective
        show stageIndexCongrEquiv Y hmk hk2
            ((stageIndexCongrEquiv Y hmk hk2).symm (DirectSum.of _ p (s p))) =
          stageIndexCongrEquiv Y hmk hk2
            (DirectSum.of _ (⟨p.1, le_trans p.2.1 hmk,
              le_trans p.2.2.1 hmk, p.2.2.2⟩ : stageIndex m k) (s p))
        rw [LinearEquiv.apply_symm_apply, h1]
      have hsum_m : (∑ p ∈ s.support, (if hpm : p.1.1 ≤ m ∧ p.1.2 ≤ m then
            stageKunnethEquiv Y htrivial m k
              (DirectSum.of _ (⟨p.1, hpm.1, hpm.2, p.2.2.2⟩ : stageIndex m k) (s p))
          else 0)) =
          stageKunnethEquiv Y htrivial m k ((stageIndexCongrEquiv Y hmk hk2).symm s) := by
        rw [hcongsymm, map_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [dif_pos ⟨le_trans p.2.1 hmk, le_trans p.2.2.1 hmk⟩]
      rw [hsum_m, ← hsm, LinearEquiv.apply_symm_apply]
    · have hmk2 : m ≤ k := by omega
      have hc : (x.val m) k = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y hmk2) k).hom
          ((x.val k) k) := by
        have h1 := congrArg (fun z => z k)
          (torusBorelCohomology_pullback_inclusion x hmk2)
        rw [Stack.ordinaryCohomologyPullback_apply] at h1
        exact h1.symm
      rw [hc, ← hEk]
      conv_rhs => rw [hsupp]
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro p _
      exact (stageKunnethEquiv_incl_pullback Y htrivial hmk2 k p (s p)).symm
  · rw [DirectSum.of_eq_of_ne _ _ _ hk', Finset.sum_eq_zero]
    intro p _
    rw [groupTerm_component_tot Y htrivial p.1.1 p.1.2 (k - 2 * p.1.1 - 2 * p.1.2)
      m k' (E p) (hE p) ((E p).symm (s p)),
      dif_neg (fun h => hk' (by have h1 := h.1; have h2 := p.2.2.2; omega : k' = k))]

/-- The tensor map from polynomials times rational cohomology to Borel
cohomology is surjective. -/
theorem tensorMapC_surjective :
    Function.Surjective (trivialTorusBorelTensorMapC Y htrivial) := by
  intro x
  obtain ⟨N, hN⟩ := ((mem_torusBorelCohomology_iff x.val).mp x.property).2
  rw [← sum_degreePart Y x N hN]
  have key : ∀ s : Finset ℕ, ∃ t : MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ,
      trivialTorusBorelTensorMapC Y htrivial t =
        ∑ k ∈ s, degreePart Y x k := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert k s hk ih =>
      obtain ⟨t₁, ht₁⟩ := exists_tensorMapC_degreePart Y htrivial x k
      obtain ⟨t₂, ht₂⟩ := ih
      exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂, Finset.sum_insert hk]⟩
  exact key _

end HodgeAtoms
