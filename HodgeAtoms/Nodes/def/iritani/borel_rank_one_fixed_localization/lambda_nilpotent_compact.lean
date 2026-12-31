module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.mv_kernel
import SymplecticGeometry.AlgebraicTopology.Cohomology.Empty

public section

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- Local nilpotence of the Borel parameter on invariant neighborhoods is
uniform on an invariant open neighborhood of any compact subset. -/
theorem borelLambda_nilpotent_near_compact
    (K : Type) [CommRing K] (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : Set Z) (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ U : SubMulAction ℂˣ Z, z ∈ U ∧ IsOpen (U : Set Z) ∧
      ∃ n : ℕ, borelLambda U K ^ n = 0) :
    ∃ V : SubMulAction ℂˣ Z, s ⊆ (V : Set Z) ∧ IsOpen (V : Set Z) ∧
      ∃ N : ℕ, borelLambda V K ^ N = 0 := by
  classical
  have pull {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [MulAction ℂˣ A] [MulAction ℂˣ B] [ContinuousSMul ℂˣ A] [ContinuousSMul ℂˣ B]
      (f : C(A,B)) (hf : ∀ (t : ℂˣ) (a : A), f (t • a) = t • f a)
      (n : ℕ) (hn : borelLambda B K ^ n = 0) :
      borelLambda A K ^ n = 0 := by
    rw [← borelCohomologyRingPullback_lambda f hf, ← map_pow, hn, map_zero]
  have join (U V : SubMulAction ℂˣ Z) (ho : IsOpen (U : Set Z)) (hp : IsOpen (V : Set Z))
      (n m : ℕ) (hn : borelLambda U K ^ n = 0) (hm : borelLambda V K ^ m = 0) :
      ∃ W : SubMulAction ℂˣ Z, (U : Set Z) ∪ (V : Set Z) ⊆ (W : Set Z) ∧
        IsOpen (W : Set Z) ∧ ∃ N : ℕ, borelLambda W K ^ N = 0 := by
    let W : SubMulAction ℂˣ Z :=
      ⟨(U : Set Z) ∪ (V : Set Z), fun t _ h => Or.imp (U.smul_mem' t) (V.smul_mem' t) h⟩
    let A : SubMulAction ℂˣ W :=
      ⟨{w | w.val ∈ U}, fun t _ h => U.smul_mem' t h⟩
    let B : SubMulAction ℂˣ W :=
      ⟨{w | w.val ∈ V}, fun t _ h => V.smul_mem' t h⟩
    have ha : borelLambda A K ^ (n+m) = 0 := by
      rw [pow_add, pull (⟨fun x => ⟨x.val.val, x.prop⟩, (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
        (fun x : A => x.prop)⟩ : C(A,U)) (fun _ _ => rfl) n hn, zero_mul]
    have hb : borelLambda B K ^ (n+m) = 0 := by
      rw [pow_add, pull (⟨fun x => ⟨x.val.val, x.prop⟩,
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩ : C(B,V))
        (fun _ _ => rfl) m hm, mul_zero]
    let D := A ⊓ B
    have hd : borelLambda D K ^ (n+m) = 0 :=
      pull (⟨fun x => ⟨x.val, x.prop.1⟩, continuous_subtypeVal.subtype_mk _⟩ : C(D,A))
        (fun _ _ => rfl) _ ha
    refine ⟨W, Set.Subset.rfl, ho.union hp, (n+m)+(n+m), ?_⟩
    rw [pow_add]
    exact borelMayerVietoris_lambda_kernel K W A B D
      (ho.preimage continuous_subtypeVal) (hp.preimage continuous_subtypeVal)
      (fun w => w.prop) (fun _ => Iff.rfl) _ hd _
      (by rw [map_pow, borelCohomologyRingPullback_lambda, ha])
      (by rw [map_pow, borelCohomologyRingPullback_lambda, hb])
  choose U hu ho hn using fun z : s => h z.val z.prop
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun z => (U z : Set Z)) ho
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hu _⟩)
  suffices H : ∀ a : Finset s, ∃ V : SubMulAction ℂˣ Z, (∀ z ∈ a, (U z : Set Z) ⊆ V) ∧
      IsOpen (V : Set Z) ∧ ∃ N : ℕ, borelLambda V K ^ N = 0 by
    obtain ⟨V, hv, hv', hn'⟩ := H t
    refine ⟨V, ?_, hv', hn'⟩
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hz)
    obtain ⟨hit, hui⟩ := Set.mem_iUnion.mp hi
    exact hv i hit hui
  intro a
  induction a using Finset.induction_on with
  | empty =>
    let V : SubMulAction ℂˣ Z := ⟨∅, fun _ _ h => h.elim⟩
    have : IsEmpty V := ⟨fun x => x.prop.elim⟩
    have (n : ℕ) : IsEmpty (borelApproximation V n) :=
      ⟨fun x => TauCeti.BalancedProduct.ind (fun _ v => isEmptyElim v) x⟩
    have (n : ℕ) : Subsingleton (borelCohomology (ModuleCat.of K K) V n) :=
      TopCat.subsingleton_singularCohomology_of_isEmpty (R := ModuleCat.of K K)
        (k := K) (M := ModuleCat.of K K) (borelApproximation V n) n
    exact ⟨V, by simp, isOpen_empty, 1, Subsingleton.elim _ _⟩
  | @insert i a _ ih =>
    obtain ⟨V, hv, hv', m, hm⟩ := ih
    obtain ⟨n, hni⟩ := hn i
    obtain ⟨W, hw, hw', N, hN⟩ := join (U i) V (ho i) hv' n m hni hm
    refine ⟨W, ?_, hw', N, hN⟩
    intro j hj z hz
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hw (Or.inl hz)
    · exact hw (Or.inr (hv j hj hz))

end HodgeAtoms
