module

public import TauCeti.Geometry.Convex.FullSimplex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

public section

namespace HodgeAtoms

/-- The tail-sum linear equivalence of `EuclideanSpace ℝ (Fin n)`: it sends `z` to
its tail sums `j ↦ ∑ k ≥ j, z k`, has determinant `1`, and identifies the full simplex
with antitone vectors in the unit cube. -/
theorem fullSimplex_tailEquiv (n : ℕ) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ z j, T z j = ∑ k : Fin n with j ≤ k, z k) ∧
        LinearMap.det T.toLinearMap = 1 ∧
        (∀ z, z ∈ TauCeti.fullSimplex n ↔
          Antitone (T z : Fin n → ℝ) ∧ ∀ j, T z j ∈ Set.Icc (0 : ℝ) 1) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z => WithLp.toLp 2 (fun j => ∑ k with j ≤ k, z k)
      map_add' := by
        intro x y
        ext j
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext j
        simp [Finset.mul_sum] }
  have hL : ∀ (z : EuclideanSpace ℝ (Fin n)) (j : Fin n),
      L z j = ∑ k with j ≤ k, z k := fun z j => rfl
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hentry : ∀ i j : Fin n,
      LinearMap.toMatrix b b L i j = if i ≤ j then (1 : ℝ) else 0 := by
    intro i j
    have hrepr : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : Fin n), b.repr x t = x t :=
      fun x t => rfl
    have hb : ∀ j : Fin n, b j = EuclideanSpace.single j (1 : ℝ) := by
      intro j
      ext t
      simp [b]
    rw [LinearMap.toMatrix_apply, hrepr, hb, hL]
    simp
  have hdetL : LinearMap.det L = 1 := by
    have hmat : LinearMap.toMatrix b b L =
        Matrix.of (fun i j : Fin n => if i ≤ j then (1 : ℝ) else 0) :=
      Matrix.ext hentry
    have h := LinearMap.det_toMatrix b L
    rw [hmat] at h
    rw [← h, Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      simp only [Matrix.of_apply, id_eq] at hij ⊢
      simp [show ¬ i ≤ j by omega]
  let T := LinearMap.equivOfDetNeZero L (by rw [hdetL]; norm_num)
  have hT : ∀ z : EuclideanSpace ℝ (Fin n), T z = L z := fun z => rfl
  have happly : ∀ (z : EuclideanSpace ℝ (Fin n)) (j : Fin n),
      T z j = ∑ k with j ≤ k, z k := by
    intro z j
    rw [hT z]
    exact hL z j
  have hdetT : LinearMap.det T.toLinearMap = 1 := hdetL
  refine ⟨T, happly, hdetT, ?_⟩
  intro z
  rw [TauCeti.mem_fullSimplex_iff]
  have hrec : ∀ j : Fin n,
      (∑ k with j ≤ k, z k) = z j + ∑ k with j < k, z k := by
    intro j
    have hset : Finset.univ.filter (fun k : Fin n => j ≤ k) =
        insert j (Finset.univ.filter (fun k : Fin n => j < k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl heq.symm
      · rintro (rfl | hlt)
        · exact le_refl _
        · exact hlt.le
    rw [hset, Finset.sum_insert (by simp)]
  constructor
  · rintro ⟨hz0, hzsum⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      rw [happly z b, happly z a]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact le_trans hab hk
      · intro k _ _
        exact hz0 k
    · intro j
      rw [Set.mem_Icc, happly z j]
      refine ⟨Finset.sum_nonneg fun k _ => hz0 k, ?_⟩
      calc (∑ k with j ≤ k, z k) ≤ ∑ k, z k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => hz0 k)
        _ ≤ 1 := hzsum
  · rintro ⟨hanti, hmem⟩
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hj : j.val + 1 < n
      · let j' : Fin n := ⟨j.val + 1, hj⟩
        have hfilter : Finset.univ.filter (fun k : Fin n => j < k) =
            Finset.univ.filter (fun k : Fin n => j' ≤ k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          show j.val < k.val ↔ j.val + 1 ≤ k.val
          omega
        have hle : T z j' ≤ T z j := hanti (by
          show j.val ≤ j.val + 1
          omega)
        rw [happly z j', happly z j, ← hfilter, hrec j] at hle
        linarith
      · have hempty : Finset.univ.filter (fun k : Fin n => j < k) = ∅ := by
          apply Finset.filter_false_of_mem
          intro k _ hk
          have hklt : j.val < k.val := hk
          have hklt' := k.isLt
          omega
        have hjz : T z j = z j := by
          rw [happly z j, hrec j, hempty]
          simp
        rw [← hjz]
        exact (hmem j).1
    · by_cases hn : n = 0
      · subst hn
        simp
      · let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hfilter0 : Finset.univ.filter (fun k : Fin n => j0 ≤ k) = Finset.univ :=
          Finset.filter_true_of_mem fun k _ => Nat.zero_le k.val
        have htot : (∑ k, z k) = T z j0 := by
          rw [happly z j0, hfilter0]
        rw [htot]
        exact (hmem j0).2

end HodgeAtoms
