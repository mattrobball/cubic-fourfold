module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Topology.Algebra.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_curve_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_novikov_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_neighborhoods

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_continuity

public noncomputable section
open Filter TauCeti
open scoped Topology TensorProduct
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms

/-- Continuous maps to discrete levels turn unconditional sums into eventual finite formulas. -/
theorem chart_eventual_sum_of_continuous
    {D A B : Type} [AddCommMonoid A] [TopologicalSpace A]
    (p : A → B) (hp : @Continuous A B _ ⊥ p) {x : A} {f : D → A}
    (hx : HasSum f x) :
    ∃ s : Finset D, ∀ t, s ⊆ t → p x = p (∑ d ∈ t, f d) := by
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  have ht : Tendsto (fun t : Finset D => p (∑ d ∈ t, f d)) atTop (𝓝 (p x)) :=
    (hp.tendsto x).comp (show Tendsto (fun t : Finset D => ∑ d ∈ t, f d) atTop (𝓝 x) from hx)
  rw [nhds_discrete, tendsto_pure, eventually_atTop] at ht
  obtain ⟨s, hs⟩ := ht
  exact ⟨s, fun t h => (hs t h).symm⟩

set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
    {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra tgt e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading tgt e bound hb0 hsup
local notation "raw[" k "," q "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ]
    (1 : NatBulkSuperPolynomialAlgebra ℂ d))
local notation "proj[" w "," n "]" => (fun y =>
  (tgt.quotData.quotientTower w).limπ n (degreewiseCompletionComponent tgt.quotData y w))

/-- The continuous Novikov extension with exponential character, with its finite formula
in every degree and level of the ambient completion. -/
theorem exists_chart_twisted_extension
    (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q)
    (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite)
    {D : Type} [AddCommMonoid D] {E : D →+ ℝ}
    (S : Subalgebra ℂ (NovikovSeries ℂ D E)) (deg : D → ℤ)
    (hs : ∀ x : S, (deg '' Function.support x.val.coeff).Finite)
    (q : D →+ ↥QW) (k : D →+ ℤ) (h : ℂ)
    (hdeg : ∀ a, degC (q a) - 2 * k a = deg a)
    (hpole : ∀ a, -(bound (q a).val 0 : ℤ) ≤ k a)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite) :
    ∃ U : UniformSpace Chart, IsUniformAddGroup Chart ∧ IsTopologicalRing Chart ∧
      T2Space Chart ∧ (∀ w, IsComplete (Gr w : Set Chart)) ∧
      (∀ V ∈ 𝓝 (0 : Chart), ∃ J : Ideal Chart, J.IsTwoSided ∧ J.IsHomogeneous Gr ∧
        IsOpen (J : Set Chart) ∧ (J : Set Chart) ⊆ V) ∧
      (∀ x : Chart, chartCoeffHom tgt 0 (x : ↥tgt.algebra) = 0 → IsTopologicallyNilpotent x) ∧
      (∀ w n, @Continuous Chart _ _ ⊥ (fun x : Chart =>
        proj[w,n] (chartAlgEquiv tgt (x : ↥tgt.algebra)))) ∧
      (∀ {ι : Type} [Finite ι] (b : ι → ℤ) (w : ℤ) (p : ℤ → ι → ZMod 2)
        (x : ℤ → ι → Chart), (∀ l a, x l a ∈ Gr (w - b a - 2 * l, p l a)) →
        ∀ V ∈ 𝓝 (0 : Chart), {j : ℤ × ι | x j.1 j.2 ∉ V}.Finite) ∧
      ∃ (δ : ℝ) (I : ℕ → Ideal Chart) (φ : S →A[ℂ] Chart) (m : D → Chart),
      0 < δ ∧
      (∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
        (n : ℝ) * δ ≤ chartIndexWeight wt e bound i) ∧
      (∀ B : ℝ, {i | i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite) ∧
      (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)) ∧
      (∀ a, chartAlgEquiv tgt (m a : ↥tgt.algebra) = Complex.exp (h * (k a : ℂ)) •
        degreewiseCompletionCanonicalMap tgt.quotData raw[k a,q a]) ∧
      (∀ x : S, HasSum (fun a => x.val.coeff a • m a) (φ x)) ∧
      (∀ w (x : S), (∀ a, x.val.coeff a ≠ 0 → deg a = w) → φ x ∈ Gr (w, 0)) ∧
      ∀ (x : S) w n, ∃ s : Finset D, ∀ t, s ⊆ t →
        proj[w,n] (chartAlgEquiv tgt (φ x : ↥tgt.algebra)) =
          proj[w,n] (degreewiseCompletionCanonicalMap tgt.quotData
            (∑ a ∈ t, (Complex.exp (h * (k a : ℂ)) * x.val.coeff a) • raw[k a,q a])) := by
  obtain ⟨δ, hδ, I, hl, hI, hI2, hanti, _, hmul, hinf, hfin⟩ :=
    exists_chartSubalgebra_filtration tgt e bound hb0 hsup hwtpos hwtfin
  obtain ⟨U, hUA, hTR, hT2, hB, hc, hnil⟩ :=
    exists_chartSubalgebra_uniformity tgt e bound hb0 hsup hwtfin δ hδ I hI hI2 hanti hmul hinf
  have hz := exists_chartSubalgebra_level_projection_zero tgt e bound hb0 hsup hwtfin δ hδ I hI
  refine ⟨U, hUA, hTR, hT2, hc, ?_, ?_, ?_, ?_, ?_⟩
  · exact chartSubalgebra_homogeneous_neighborhoods tgt e bound hb0 hsup δ I hI hI2 hB
  · exact chartSubalgebra_nilpotent_of_constant_zero tgt e bound hb0 hsup δ I hI hl hnil
  · exact fun w n => chartSubalgebra_continuous_level tgt e bound hb0 hsup I hB w n (hz w n)
  · intro ι hι b w p x hx
    exact chartSubalgebra_loop_finite tgt e bound hb0 hsup δ I hI hB hfin b w p x hx
  let χ (a : D) := Complex.exp (h * (k a : ℂ))
  have hzero : χ 0 = 1 := by simp [χ]
  have hadd : ∀ a b, χ (a + b) = χ a * χ b := by
    intro a b
    simp only [χ, map_add, Int.cast_add, mul_add, Complex.exp_add]
  obtain ⟨m, hm0, hm, hg, hf, hread⟩ := exists_chart_curve_monomials tgt e bound hb0 hsup
    δ I hI hfin q k χ hzero hadd deg hdeg hpole hfib
  obtain ⟨φ, hφ, hφg⟩ := exists_chart_novikov_evaluation S deg hs (fun w => Gr (w, 0))
    (fun w => hc (w, 0)) I hB m hm0 hm hg hf
  refine ⟨δ, I, φ, m, hδ, hI, hfin, hB, hread, hφ, hφg, ?_⟩
  intro x w n
  let P := fun y : Chart => proj[w,n] (chartAlgEquiv tgt (y : ↥tgt.algebra))
  have hP : @Continuous Chart _ _ ⊥ P :=
    chartSubalgebra_continuous_level tgt e bound hb0 hsup I hB w n (hz w n)
  obtain ⟨s, hs'⟩ := chart_eventual_sum_of_continuous P hP (hφ x)
  refine ⟨s, fun t ht => (hs' t ht).trans ?_⟩
  apply congrArg proj[w,n]
  let inc := (chartSubalgebra tgt e bound hb0 hsup).val
  change chartAlgEquiv tgt (inc (∑ a ∈ t, x.val.coeff a • m a)) = _
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, map_smul, map_smul]
  change x.val.coeff a • chartAlgEquiv tgt (m a : ↥tgt.algebra) = _
  rw [hread, smul_smul, mul_comm]

end HodgeAtoms
