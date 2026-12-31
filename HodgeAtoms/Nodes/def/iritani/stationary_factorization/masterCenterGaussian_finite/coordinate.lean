module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import Mathlib.RingTheory.LaurentSeries

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ruling
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.bulk_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.constant
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.completed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
namespace HodgeAtoms
open QRR

section

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J]
    (degree : J → ℕ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "H" => (CohomologyRing Z)
local notation "ω" => (energyOnEffectiveNumericalClasses (SmoothProjectiveComplexVariety.structureMap Z) 𝒜)
local notation "wt" => (bulkWeightOfFinset degree U)
local notation "pos" => (bulkPos (U := U))

local notation "Coeff" => (variableRing Z 𝒜 pos wt)

include h𝒜 in
/-- Monomial coordinates extended by zero on forbidden indices. -/
theorem masterCenterGaussian_coordinate :
    letI := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    ∃ A : D × ℤ → (↥U →₀ ℕ) → Coeff →ₗ[ℂ] ℂ,
      (A 0 0 1 = 1 ∧ ∀ y, IsTopologicallyNilpotent y → A 0 0 y = 0) ∧
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
        A x m = 0) ∧
      (∀ x m (y : Coeff) (k : ℤ) (p : ZMod 2),
        y ∈ SupercommutativeRing.grading (A := Coeff) (k,p) →
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ))) ≠ k → A x m y = 0) ∧
        (∀ (d : D) (L : ℕ) 
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ (y : Coeff) (rep : Poly D wt),
            Ideal.Quotient.mk (filtration ω wt pos n) rep =
              stageProjection (novikovDegree Z) ω wt pos n y →
            (polyBasis D wt).repr rep ((L,d),(a,s)) = A (d,L) m y) := by
  classical
  letI := qrrRingSupercommutative Z 𝒜 pos wt
  letI := qrrRingUniformSpace Z 𝒜 pos wt
  have hω : ∀ d : D, 0 ≤ ω d := (ampleEnergy_nonneg_and_finite Z.over.hom 𝒜 h𝒜).1
  choose A hA using fun i => (existsUnique_coefficientRing_coordinate (novikovDegree Z)
    ω wt pos (fun _ _ => map_add _ _ _) hω i).exists
  let a (m : ↥U →₀ ℕ) : {u // Even (wt u)} →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun u => m u.1
  let s (m : ↥U →₀ ℕ) := Finset.univ.filter fun u : {u // Odd (wt u)} => m u.val = 1
  let i (x : D × ℤ) (m : ↥U →₀ ℕ) : PolyIndex D wt :=
    ((x.2.toNat,x.1),(a m,s m))
  let bad (x : D × ℤ) (m : ↥U →₀ ℕ) := x.2 < 0 ∨ ∃ b : ↥U,
    Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b
  have odd (b : ↥U) : Odd (wt b) ↔ Odd ((degree (ofLex b.1).1 : ℤ)) := by
    rw [bulkWeightOfFinset_formula, Int.odd_iff, Int.odd_iff]
    omega
  refine ⟨fun x m => if bad x m then 0 else A (i x m), ?_, ?_, ?_, ?_⟩
  · have h : ¬ bad 0 0 := by simp [bad]
    have hi : i 0 0 = ((0,0),(0,∅)) := by
      have ha : a 0 = 0 := by ext; simp [a]
      simp [i, ha, s]
    simp only [ite_eq_right h, hi]
    exact coefficientRing_coordinate_constant Z 𝒜 h𝒜 wt pos _ (hA _)
  · intro x m h
    exact ite_eq_left h
  · intro x m y k p hy hk
    by_cases hb : bad x m
    · simp only [ite_eq_left hb, LinearMap.zero_apply]
    simp only [ite_eq_right hb]
    apply coefficientRing_coordinate_degree Z 𝒜 h𝒜 wt pos bulkPos_strictMono _ _ (hA _) y k p hy
    have hn : 0 ≤ x.2 := le_of_not_gt fun h => hb (Or.inl h)
    have hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s m then 1 else 0 := by
      intro u h
      have hm : m u ≤ 1 := le_of_not_gt fun h' => hb (.inr ⟨u,(odd u).mp h,h'⟩)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      split <;> omega
    dsimp only [i]
    rw [polyDegree_bulk (novikovDegree Z) wt x.2.toNat x.1 m (a m) (s m)
      (fun _ _ => rfl) (fun u h => by
        by_cases hh : (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s m <;> simpa [hh] using hs u h),
      Int.toNat_of_nonneg hn,
      novikovDegree_eq_ordinaryNovikovDegree]
    rw [Finsupp.sum_embDomain] at hk
    simp only [bulkWeightOfFinset_formula]
    exact hk
  · intro d L m a' s' ha hs
    have hb : ¬ bad (d,L) m := by
      rintro (h|⟨b,h,hb⟩)
      · exact (Int.natCast_nonneg L).not_gt h
      rw [hs b ((odd b).mpr h)] at hb
      split at hb <;> omega
    have ha' : a m = a' := Finsupp.ext fun u => (ha u.val u.property).symm
    have hs' : s m = s' := by
      ext u
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hs u.val u.property]
      simp
    have hi : i (d,L) m = ((L,d),(a',s')) := by simp [i, ha', hs']
    obtain ⟨N,hN⟩ := hA ((L,d),(a',s'))
    refine ⟨N, fun n hn y rep he => ?_⟩
    simp only [ite_eq_right hb, hi]
    exact (hN n hn y rep he).symm

end
end HodgeAtoms
