module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_neighborhoods
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twisted_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import Mathlib.Topology.Algebra.InfiniteSum.Basic

public noncomputable section
open Filter
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped TensorProduct Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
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

/-- At every level of the completion a convergent sum in the chart ring is given by the finite
partial sums of representatives, which may be indexed by a larger set in which the other terms
vanish. -/
theorem chart_level_sum [UniformSpace Chart] {A K : Type} (ι : A → K)
    (hι : Function.Injective ι) (f : A → Chart) (x : Chart) (hx : HasSum f x)
    (y : K → (chartLaur.1 ⊗[ℂ] AddMonoidAlgebra ℂ ↥QW) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
    (hy : ∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
      degreewiseCompletionCanonicalMap tgt.quotData (y (ι a)))
    (hy0 : ∀ i, i ∉ Set.range ι → y i = 0) (w : ℤ) (n : ℕ)
    (hc : @Continuous Chart _ _ ⊥ (fun x : Chart =>
      (tgt.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt (x : ↥tgt.algebra)) w))) :
    ∃ s : Finset K, ∀ t, s ⊆ t →
      (tgt.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt (x : ↥tgt.algebra)) w) =
      (tgt.quotData.quotientTower w).limπ n (degreewiseCompletionComponent tgt.quotData
        (degreewiseCompletionCanonicalMap tgt.quotData (∑ i ∈ t, y i)) w) := by
  have h1 : HasSum (Function.extend ι f 0) x := (hι.hasSum_iff fun i hi => by
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]; rfl).mp (by
      convert hx using 1
      funext a
      exact hι.extend_apply f 0 a)
  obtain ⟨s, hs⟩ := chart_eventual_sum_of_continuous _ hc h1
  refine ⟨s, fun t ht => (hs t ht).trans ?_⟩
  have h2 : ∀ i, chartAlgEquiv tgt ((Function.extend ι f 0 i : Chart) : ↥tgt.algebra) =
      degreewiseCompletionCanonicalMap tgt.quotData (y i) := by
    intro i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      rw [hι.extend_apply]
      exact hy a
    · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩, hy0 i hi, map_zero]
      exact map_zero _
  have h3 : chartAlgEquiv tgt ((∑ i ∈ t, Function.extend ι f 0 i : Chart) : ↥tgt.algebra) =
      degreewiseCompletionCanonicalMap tgt.quotData (∑ i ∈ t, y i) := by
    rw [map_sum, ← Subalgebra.coe_val, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => h2 i
  simp only [h3]

/-- A homogeneous element of the chart ring has no component in another degree. -/
theorem chart_component_eq_zero (w : ℤ) (p : ZMod 2) (x : Chart) (hx : x ∈ Gr (w, p)) (v : ℤ)
    (hv : v ≠ w) : degreewiseCompletionComponent tgt.quotData
      (chartAlgEquiv tgt (x : ↥tgt.algebra)) v = 0 := by
  have hiff := (isActualConeBulkStructure_iff tgt (chartAlgEquiv tgt) _ _ _).mp
    (chartAmbientStructure_actual tgt)
  exact ((hiff.1 w p _).mp ((mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp hx)).1 v hv

/-- A homogeneous element of the chart ring has homogeneous representatives at every level. -/
theorem chart_representative (w : ℤ) (p : ZMod 2) (x : Chart) (hx : x ∈ Gr (w, p)) (n : ℕ) :
    ∃ y : (chartLaur.1 ⊗[ℂ] AddMonoidAlgebra ℂ ↥QW) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d,
      y ∈ Submodule.span ℂ {z | ∃ a b c : ℤ, a + b + c = w ∧
        ∃ s ∈ chartLaur.2.2.2.1 a, ∃ m ∈ AddMonoidAlgebra.gradeBy ℂ degC b,
          ∃ t ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (c, p),
            z = (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] t} ∧
      (tgt.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt (x : ↥tgt.algebra)) w) =
      (tgt.quotData.quotientTower w).limπ n (degreewiseCompletionComponent tgt.quotData
        (degreewiseCompletionCanonicalMap tgt.quotData y) w) :=
  coneBulk_bidegree_representatives tgt (chartAlgEquiv tgt) (chartAmbientStructure_actual tgt) w p _
    ((mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp hx) n

/-- The Laurent monomial without a power of `z` in the chart ring. -/
theorem chartLaurT_of_zero (k : ℤ) :
    chartLaur.presentation.polynomialMap
      (LaurentPolynomial.C (Polynomial.X ^ ((0 : ℤ).toNat)) * LaurentPolynomial.T k) =
      chartLaurT k := by
  rw [chartLaurT_eq, Int.toNat_zero, pow_zero, map_one, one_mul]

omit [Finset.HasAntidiagonal ↥QW] in
/-- A family placed in the coefficient of `z ^ 0` is small when its members are topologically
nilpotent, and it then lies in the displacements if they have the degrees of the coordinates. -/
theorem mem_germDisplacements_of_zeroth {A : Type} [Ring A] [SupercommutativeRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] {L : ℕ} (degree : Fin L → ℕ)
    (τ : Fin L → A) (hn : ∀ a, IsTopologicallyNilpotent (τ a))
    (hd : ∀ a, τ a ∈ SupercommutativeRing.grading (A := A)
      (2 - (degree a : ℤ), -(degree a : ZMod 2))) :
    (fun (k : ℕ) a => if k = 0 then τ a else 0) ∈
      germDisplacements (A := A) fun i => (degree i : ℤ) := by
  refine (mem_germDisplacements_iff _ _).mpr ⟨fun k i => ?_, fun k i => ?_, fun U hU => ?_⟩
  · by_cases hk : k = 0
    · subst hk
      simpa using hd i
    · simp only [ite_eq_right hk]
      exact zero_mem _
  · by_cases hk : k = 0
    · simp only [ite_eq_left hk]
      exact hn i
    · simp only [ite_eq_right hk]
      exact IsTopologicallyNilpotent.zero
  · refine (Set.finite_range fun i : Fin L => ((0 : ℕ), i)).subset ?_
    rintro ⟨k, i⟩ hi
    by_cases hk : k = 0
    · exact ⟨i, by rw [hk]⟩
    · refine absurd (mem_of_mem_nhds hU) ?_
      have h1 : (if k = 0 then τ i else 0) ∉ U := hi
      rwa [ite_eq_right hk] at h1

end HodgeAtoms
