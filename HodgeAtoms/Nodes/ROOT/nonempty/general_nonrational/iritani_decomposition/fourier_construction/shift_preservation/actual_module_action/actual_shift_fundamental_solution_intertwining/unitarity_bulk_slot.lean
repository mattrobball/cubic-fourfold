module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import Mathlib.Data.Finsupp.Multiset

public section
namespace HodgeAtoms

/-- The normalized word sum uses a missing slot constantly and a singleton
slot linearly, independently of any permutation law on the evaluation. -/
theorem descendantBulkCoefficient_slot {A H V I : Type*} [CommRing A]
    [AddCommGroup H] [Module A H] [AddCommGroup V] [Module ℚ V] [Module A V]
    [SMulCommClass ℚ A V] [LinearOrder I]
    (E : List H → V) (hE : ∀ l r : List H, IsLinearMap A (fun z => E (l ++ z :: r)))
    (x : I → H) (o : I → Bool) (m : I →₀ ℕ) (i : I) :
    let F := fun z => descendantBulkCoefficient o m fun w => E (w.map (Function.update x i z))
    (m i = 0 → ∀ z, F z = F (x i)) ∧ (m i = 1 → IsLinearMap A F) := by
  classical
  intro F
  by_cases hrep : ∃ j ∈ m.support, o j = true ∧ 1 < m j
  · have h (z : H) : F z = 0 := descendantBulkCoefficient_of_repeated o m _ hrep
    exact ⟨fun _ z => (h z).trans (h _).symm,
      fun _ => ⟨fun a b => by simp only [h, add_zero], fun c a => by simp only [h, smul_zero]⟩⟩
  have hc (w : List I) (hw : w ∈ m.toMultiset.toList.permutations.toFinset) :
      w.count i = m i := by
    have hp := List.mem_permutations.mp (List.mem_toFinset.mp hw)
    rw [hp.count_eq i, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hmap (w : List I) (hw : w.count i = 0) (z : H) :
      w.map (Function.update x i z) = w.map x :=
    List.map_congr_left fun j hj =>
      Function.update_of_ne (fun h : j = i => List.count_eq_zero.mp hw (h ▸ hj)) z x
  constructor
  · intro hi z
    dsimp only [F]
    rw [descendantBulkCoefficient_eq_sum_words o m _ hrep,
      descendantBulkCoefficient_eq_sum_words o m _ hrep]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hmap w ((hc w hw).trans hi) z, hmap w ((hc w hw).trans hi) (x i)]
  · intro hi
    have hlin (w : List I) (hw : w ∈ m.toMultiset.toList.permutations.toFinset) :
        IsLinearMap A (fun z => E (w.map (Function.update x i z))) := by
      have hcount := (hc w hw).trans hi
      have hmem : i ∈ w := by
        by_contra hn
        rw [List.count_eq_zero.mpr hn] at hcount
        contradiction
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hmem
      rw [List.count_append, List.count_cons_self] at hcount
      have hl : l.count i = 0 := by omega
      have hr : r.count i = 0 := by omega
      simp only [List.map_append, List.map_cons, Function.update_self, hmap l hl, hmap r hr]
      exact hE _ _
    constructor
    · intro a b
      dsimp only [F]
      simp only [descendantBulkCoefficient_eq_sum_words o m _ hrep,
        ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(hlin w hw).map_add]
    · intro c a
      dsimp only [F]
      simp only [descendantBulkCoefficient_eq_sum_words o m _ hrep]
      rw [← smul_comm _ c, Finset.smul_sum (r := c)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(hlin w hw).map_smul, smul_comm _ c]

/-- A fundamental solution coefficient is independent of an absent bulk insertion
and linear in an insertion that occurs once. -/
theorem genusZeroFundamentalSolution_bulk_slot
    {A H D I : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
    [Zero D] [DecidableEq D] [LinearOrder I]
    (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H)
    (hcor : ∀ d k (l r : List H), IsLinearMap A (fun z => cor d k (l ++ z :: r)))
    (x : I → H) (o : I → Bool) (a : H) (p : Bool) (d : D) (m : I →₀ ℕ) (k : ℕ) (i : I) :
    let F := fun z => genusZeroFundamentalSolution B (Function.update x i z) o cor a p d m k
    (m i = 0 → ∀ z, F z = F (x i)) ∧ (m i = 1 → IsLinearMap A F) := by
  classical
  intro F
  cases k with
  | zero =>
    constructor
    · intro _ z
      simp only [F, genusZeroFundamentalSolution_zero]
    · intro hi
      have h : ¬(d = 0 ∧ m = 0) := by
        rintro ⟨_,rfl⟩
        simp at hi
      constructor <;> intros <;> simp [F, genusZeroFundamentalSolution_zero, h]
  | succ k =>
    have hs := descendantBulkCoefficient_slot (A := A) (fun w => cor d k (a :: w))
      (fun l r => hcor d k (a :: l) r) x o m i
    constructor
    · intro hi z
      simp only [F, genusZeroFundamentalSolution_succ, hs.1 hi z]
    · intro hi
      by_cases h : d = 0 ∧ m = 0
      · obtain ⟨_,rfl⟩ := h
        simp at hi
      have hl := hs.2 hi
      constructor
      · intro u v
        simp only [F, genusZeroFundamentalSolution_succ, ite_eq_right h, hl.map_add,
          map_add, smul_add]
      · intro c u
        simp only [F, genusZeroFundamentalSolution_succ, ite_eq_right h, hl.map_smul, map_smul]
        rw [smul_comm _ c]

end HodgeAtoms
