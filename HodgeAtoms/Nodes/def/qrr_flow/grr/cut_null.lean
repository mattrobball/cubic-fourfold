module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_pairing
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import Mathlib.LinearAlgebra.Multilinear.Basis
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
namespace HodgeAtoms
open QRR
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

/-- A right test independent of its nodal insertion kills the ordered cut. -/
theorem qrrFlowGRRCutNull (Y : SmoothProjectiveComplexVariety) (s : ℕ)
    (I : Finset (Fin s)) (i j : ℤ) :
    letI : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let P := fun n => TopCat.of (ComplexPoint (schemePower Y.over n))
    let pair := fun (n : ℕ) (k : ℤ)
        (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k))
        (c : Fin n → CohomologyRing Y) =>
      totalMixedKroneckerPairing ℂ (P n) (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n) c)
        (projectiveCycleClassTotal (schemePower Y.over n) k z)
    ∀ (x : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card+1)).left i))
      (y : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card+2)).left j)),
    (∀ t a, pair _ _ y (Fin.cons (α := fun _ => CohomologyRing Y) t a) =
      pair _ _ y (Fin.cons (α := fun _ => CohomologyRing Y) 0 a)) →
    ∀ a, pair _ _ (qrrFlowGRRCutProduct Y I i j x y) a = 0 := by
  classical
  intro P pair x y
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let C := qrrFlowGRRCutProduct Y I i j x y
  let k := i + j - (TopologicalSpace.dim Y.over.left : ℤ)
  let cl := fun (n : ℕ) (u : ℤ) => projectiveCycleClassTotal (schemePower Y.over n) u
  obtain ⟨M,hM,mq⟩ := qrrFlowGRRExternalTest Y _ (cl (s+1) k C)
  intro hy a
  obtain ⟨R,hR,_⟩ := qrrFlowGRRExternalTest Y _ (cl (Iᶜ.card+2) j y)
  have hz (t : CohomologyRing Y) (b : Fin (Iᶜ.card+1) → CohomologyRing Y) :
      pair _ _ y (Fin.cons (α := fun _ => CohomologyRing Y) t b) = 0 := by
    rw [hy]
    exact (hR _).symm.trans (R.map_coord_zero 0 (by simp))
  obtain ⟨m,φ,deg,hφ⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
  have hp : ∀ e, φ e ∈ DirectSum.summand ℂ (cohomologyPart Y) (deg e) := by
    intro e
    obtain ⟨t,ht⟩ := hφ e
    exact DirectSum.mem_summand.mpr ⟨t,ht.symm⟩
  have hzero : M = 0 := by
    refine Module.Basis.ext_multilinear (fun _ => φ) fun v => ?_
    let b := fun i => φ (v i)
    have h := qrrFlowGRRCutPairing Y s I i j φ deg hp (deg ∘ v) b (fun t => hp (v t)) x y
    change pair _ _ C b = _ at h
    rw [hM]
    change pair _ _ C b = 0
    rw [h]
    dsimp only [pair,P] at hz ⊢
    simp only [hz, mul_zero, smul_zero, Finset.sum_const_zero]
  exact (hM a).symm.trans (by rw [hzero]; rfl)

/-- Restrict a finite double sum to the common support rectangle. -/
theorem qrrFlowGRRTruncate (r s D : ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ u v, D < u ∨ D < v → f u v = 0) :
    (∑ u ∈ Finset.range (r+1), ∑ v ∈ Finset.range (s+1), f u v) =
      ∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
        if u ≤ r ∧ v ≤ s then f u v else 0 := by
  have aux (n : ℕ) (g : ℕ → ℂ) (hg : ∀ i, D < i → g i = 0) :
      (∑ i ∈ Finset.range (n+1), g i) =
        ∑ i ∈ Finset.range (D+1), if i ≤ n then g i else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_filter.mp hi).2)) ?_
    intro i hi hn
    simp only [Finset.mem_filter, Finset.mem_range] at hi hn
    exact hg i (by omega)
  rw [aux r _ (fun i hi => Finset.sum_eq_zero fun j _ => hf i j (.inl hi))]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ≤ r
  · simpa only [hu, ite_true, true_and] using aux s (f u) (fun v hv => hf u v (.inr hv))
  · simp [hu]

/-- Both indices of a nonzero coefficient of a power of the node
exponent are bounded by the dimension. -/
theorem qrrFlowGRRCutBound (Y : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y.scheme) (u v : ℕ)
    (h : TopologicalSpace.dim Y.over.left < u ∨ TopologicalSpace.dim Y.over.left < v) :
    ((twistExponent Y V)^u).coeff v = 0 := by
  rcases h with hu|hv
  · have he : twistExponent Y V ^ u = 0 :=
      pow_eq_zero_of_le hu (twistExponent_pow_eq_zero Y V)
    rw [he, Polynomial.coeff_zero]
  · exact cohomology_eq_zero Y (2*v) (by omega) _ (twistExponent_pow_coeff_mem Y V u v)

end HodgeAtoms
