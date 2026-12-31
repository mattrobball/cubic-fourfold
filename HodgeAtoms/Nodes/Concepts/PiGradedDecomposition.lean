module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Pi

public section

namespace HodgeAtoms.Nodes.Concepts.PiGradedDecomposition

open DirectSum

/-- A direct-sum decomposition of a family of submodules gives one of the finite product,
with each coordinate shifted by an arbitrary function into the grading index: the piece in
index `i` is the product over `k` of the `i - shift k` piece. -/
@[blueprint "pi_graded_decomposition"]
noncomputable def piGradedDecomposition {κ ι M : Type*} [Fintype κ] [DecidableEq ι]
    [AddCommGroup M] [AddGroup ι]
    (ℳ : ι → Submodule ℤ M) [DirectSum.Decomposition ℳ] (shift : κ → ι) :
    DirectSum.Decomposition (fun i =>
      AddSubgroup.pi Set.univ (fun k : κ => (ℳ (i - shift k)).toAddSubgroup)) := by
  classical
  set Pp : ι → AddSubgroup (κ → M) :=
    fun i => AddSubgroup.pi Set.univ (fun k : κ => (ℳ (i - shift k)).toAddSubgroup) with hPp
  have hmem : ∀ (i : ι) (x : κ → M), x ∈ Pp i ↔ ∀ k, x k ∈ ℳ (i - shift k) := by
    intro i x; rw [hPp]; simp [AddSubgroup.mem_pi]
  -- Evaluation of a finite sum in the direct sum.
  have heval : ∀ (t : Finset ι) (f : ι → ⨁ i, ℳ i) (j : ι),
      (∑ i ∈ t, f i) j = ∑ i ∈ t, f i j := by
    intro t f j
    simp
  -- Independence: a finitely supported family of pieces summing to zero is zero.
  have hindep : ∀ (t : Finset ι) (idx : ι → ι), Function.Injective idx → ∀ m : ι → M,
      (∀ i ∈ t, m i ∈ ℳ (idx i)) → (∑ i ∈ t, m i) = 0 → ∀ i ∈ t, m i = 0 := by
    intro t idx hidx m hm hsum
    let m' : ι → M := fun i => if h : i ∈ t then m i else 0
    have hm' : ∀ i, m' i ∈ ℳ (idx i) := by
      intro i; by_cases h : i ∈ t
      · simpa [m', h] using hm i h
      · simp [m', h]
    have hsum' : (∑ i ∈ t, m' i) = 0 := by
      refine (Finset.sum_congr rfl ?_).trans hsum
      intro i hi
      simp [m', hi]
    have hdec : (∑ i ∈ t, DirectSum.of (fun i => ℳ i) (idx i) ⟨m' i, hm' i⟩) = 0 := by
      have h1 : (∑ i ∈ t, DirectSum.of (fun i => ℳ i) (idx i) ⟨m' i, hm' i⟩)
          = ∑ i ∈ t, DirectSum.decompose ℳ (m' i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (DirectSum.decompose_of_mem ℳ (hm' i)).symm
      rw [h1, ← DirectSum.decompose_sum, hsum', DirectSum.decompose_zero]
    intro i hi
    have hcomp : (∑ i' ∈ t, DirectSum.of (fun i => ℳ i) (idx i') ⟨m' i', hm' i'⟩) (idx i) = 0 := by
      rw [hdec]; rfl
    rw [heval] at hcomp
    rw [Finset.sum_eq_single i] at hcomp
    · have h0 : m' i = 0 := by simpa using hcomp
      simpa [m', hi] using h0
    · intro i' _ hi'
      rw [DirectSum.of_eq_of_ne]
      exact fun hh => hi' (hidx hh).symm
    · intro hi'
      exact absurd hi hi'
  have hinj : Function.Injective (DirectSum.coeAddMonoidHom Pp) := by
    intro a b hab
    have hzero : DirectSum.coeAddMonoidHom Pp (a - b) = 0 := by rw [map_sub, hab, sub_self]
    ext i k
    have hk : ((a - b) i : κ → M) k = 0 := by
      by_cases h : (a - b) i = 0
      · exact congrArg (fun x : Pp i => ((x : κ → M) k)) h
      · have hmem' : ∀ j ∈ (a - b).support, (((a - b) j : κ → M) k) ∈ ℳ (j - shift k) := by
          intro j _
          exact (hmem j ((a - b) j)).1 ((a - b) j).property k
        have hsum' : (∑ j ∈ (a - b).support, (((a - b) j : κ → M) k)) = 0 := by
          have h := congrArg (fun x : κ → M => x k) hzero
          have hcoe : (DirectSum.coeAddMonoidHom Pp (a - b)) k
              = ∑ j ∈ (a - b).support, (((a - b) j : κ → M) k) := by
            rw [show DirectSum.coeAddMonoidHom Pp (a - b)
              = (a - b).sum (fun j => (Pp j).subtype) from DFinsupp.sumAddHom_apply _ _]
            rw [DFinsupp.sum, Finset.sum_apply]
            rfl
          rw [hcoe] at h
          exact h
        exact hindep _ (fun j => j - shift k) (fun x y hxy => by
          have := congrArg (· + shift k) hxy
          simpa using this) (fun j => (((a - b) j : κ → M) k)) hmem' hsum' i
          (DFinsupp.mem_support_iff.mpr h)
    simpa [sub_eq_zero] using hk
  -- Surjectivity: decompose each coordinate.
  have hsurj : Function.Surjective (DirectSum.coeAddMonoidHom Pp) := by
    intro x
    let T : κ → Finset ι := fun k => (DirectSum.decompose ℳ (x k)).support.image (fun j => j + shift k)
    let S : Finset ι := Finset.univ.biUnion T
    have hTS : ∀ k, T k ⊆ S := fun k => Finset.subset_biUnion_of_mem _ (Finset.mem_univ k)
    let xi : ι → κ → M := fun i k => (DirectSum.decompose ℳ (x k) (i - shift k) : M)
    have hxi : ∀ i, xi i ∈ Pp i := by
      intro i; rw [hmem]; intro k
      exact (DirectSum.decompose ℳ (x k) (i - shift k)).property
    have hxsum : x = ∑ i ∈ S, xi i := by
      funext k
      rw [Finset.sum_apply]
      have hsub : T k ⊆ S := hTS k
      have hzero' : ∀ i ∈ S, i ∉ T k → ((DirectSum.decompose ℳ (x k)) (i - shift k) : M) = 0 := by
        intro i _ hi
        have hmem : i - shift k ∉ (DirectSum.decompose ℳ (x k)).support := by
          intro hc
          exact hi (Finset.mem_image.mpr ⟨i - shift k, hc, sub_add_cancel i (shift k)⟩)
        simpa [DFinsupp.mem_support_iff] using hmem
      calc x k = ∑ j ∈ (DirectSum.decompose ℳ (x k)).support,
            ((DirectSum.decompose ℳ (x k)) j : M) :=
            (DirectSum.sum_support_decompose ℳ (x k)).symm
        _ = ∑ i ∈ T k, ((DirectSum.decompose ℳ (x k)) (i - shift k) : M) := by
            rw [Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)]
            apply Finset.sum_congr rfl
            intro j hj
            rw [add_sub_cancel_right]
        _ = ∑ i ∈ S, ((DirectSum.decompose ℳ (x k)) (i - shift k) : M) :=
            Finset.sum_subset hsub hzero'
    let c : ∀ i, Pp i := fun i => Subtype.mk (p := fun f : κ → M => f ∈ Pp i) (xi i) (hxi i)
    refine ⟨∑ i ∈ S, DirectSum.of (fun i => Pp i) i (c i), ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, c]
    exact hxsum.symm
  exact DirectSum.IsInternal.chooseDecomposition (ℳ := Pp) ⟨hinj, hsurj⟩

end HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
