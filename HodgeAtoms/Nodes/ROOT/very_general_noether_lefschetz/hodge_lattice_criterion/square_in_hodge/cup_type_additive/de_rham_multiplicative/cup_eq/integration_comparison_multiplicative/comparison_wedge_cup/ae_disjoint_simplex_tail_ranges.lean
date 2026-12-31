module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.Haar.Prod

public section

namespace HodgeAtoms

/-- Tail-sum ranges from the two factors are disjoint almost everywhere on the whole
ambient product. -/
@[blueprint "HodgeAtoms.ae_disjoint_simplex_tail_ranges"]
theorem ae_disjoint_simplex_tail_ranges : ∀ p q : ℕ,
    ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ∂MeasureTheory.volume,
      Disjoint (Set.range (fun j : Fin p => ∑ k : Fin p with j ≤ k, y.1 k))
        (Set.range (fun j : Fin q => ∑ k : Fin q with j ≤ k, y.2 k)) := by
  intro p q
  have key : ∀ i : Fin p, ∀ j : Fin q,
      ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ∂MeasureTheory.volume,
        (∑ k : Fin p with i ≤ k, y.1 k) ≠ ∑ k : Fin q with j ≤ k, y.2 k := by
    intro i j
    let F : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →ₗ[ℝ] ℝ :=
      { toFun := fun y => (∑ k : Fin p with i ≤ k, y.1 k) - ∑ k : Fin q with j ≤ k, y.2 k
        map_add' := by
          intro x y
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Finset.sum_add_distrib]
          ring
        map_smul' := by
          intro c x
          simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, RingHom.id_apply]
          ring }
    have hF : ∀ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        F y = (∑ k : Fin p with i ≤ k, y.1 k) - ∑ k : Fin q with j ≤ k, y.2 k :=
      fun _ => rfl
    have hpoint : F (EuclideanSpace.single i 1, 0) = 1 := by
      rw [hF]
      simp
    have hker : LinearMap.ker F ≠ ⊤ := by
      intro htop
      have hmem : (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin q))) ∈
          LinearMap.ker F := by
        rw [htop]
        exact Submodule.mem_top
      rw [LinearMap.mem_ker, hpoint] at hmem
      exact one_ne_zero hmem
    have hnull : MeasureTheory.volume (↑(LinearMap.ker F) :
        Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) = 0 :=
      MeasureTheory.Measure.addHaar_submodule _ _ hker
    rw [MeasureTheory.ae_iff]
    have hset : {y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) |
        ¬((∑ k : Fin p with i ≤ k, y.1 k) ≠ ∑ k : Fin q with j ≤ k, y.2 k)} =
        ↑(LinearMap.ker F) := by
      ext y
      simp [LinearMap.mem_ker, hF y, sub_eq_zero]
    rw [hset]
    exact hnull
  have hall : ∀ᵐ y : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
      ∂MeasureTheory.volume,
      ∀ i : Fin p, ∀ j : Fin q,
        (∑ k : Fin p with i ≤ k, y.1 k) ≠ ∑ k : Fin q with j ≤ k, y.2 k := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    rw [MeasureTheory.ae_all_iff]
    intro j
    exact key i j
  filter_upwards [hall] with y hy
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact hy i j hj.symm

end HodgeAtoms
