module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Topology.Algebra.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twist_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_family_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_coefficient_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twisted_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.graph_point_family_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_homogeneous_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph.api
import Mathlib.Topology.Algebra.InfiniteSum.Group

public noncomputable section
open Filter TauCeti
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped TensorProduct DirectSum Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))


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


local notation "J" => Lex (Fin N × ℕ)
local notation "bulk[" m "]" =>
  ((Finset.sort (Finsupp.support m) (· ≤ ·)).map fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
local notation "raw[" k "," q "," m "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk[m])

variable (θ : Lex (Fin N × ℕ) → ℤ)
    (A : AddSubmonoid ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)))
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hA : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (Ψ : ↥(chartSubalgebra tgt e bound hb0 hsup) →ₐ[ℂ] TwistSeries (familyTwist θ A hA))

open scoped Classical in
/-- The twist map at a value of the extension of the Novikov ring is the sum over the curve classes
of the coefficient times the Novikov monomial. -/
theorem chart_twistHom_extension [TopologicalSpace Chart] [IsTopologicalAddGroup Chart]
    (hmono : ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      chartAlgEquiv tgt (x : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ s, (Ψ x).coeff s = if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0)
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : Chart), (Ψ x).coeff s = 0)
    {D : Type} [AddCommMonoid D] (q : D →+ ↥QW) (k : D →+ ℤ) (χ : D → ℂ) (hχ : ∀ a, χ a ≠ 0)
    (hexA : ∀ a, (((q a).val, k a), 0) ∈ A)
    (hfib : ∀ x : Λ × ℤ, {a | ((q a).val, k a) = x}.Finite)
    (m : D → Chart) (hm : ∀ a, chartAlgEquiv tgt (m a : ↥tgt.algebra) = χ a •
      degreewiseCompletionCanonicalMap tgt.quotData
        ((chartLaurT (k a) ⊗ₜ[ℂ] AddMonoidAlgebra.single (q a) (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : NatBulkSuperPolynomialAlgebra ℂ d)))
    (c : D → ℂ) {x : Chart} (hx : HasSum (fun a => c a • m a) x) (s : (Λ × ℤ) × (J →₀ ℕ)) :
    (Ψ x).coeff s = ∑ᶠ a, c a *
      (novikovSeries θ A hA (fun a => ((q a).val, k a)) χ a).coeff s := by
  have h1 : ∀ a s, (Ψ (m a)).coeff s =
      (novikovSeries θ A hA (fun a => ((q a).val, k a)) χ a).coeff s := by
    intro a s
    have h2 : chartAlgEquiv tgt (((χ a)⁻¹ • m a : Chart) : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k a,q a,(0 : J →₀ ℕ)] := by
      have h3 : (((χ a)⁻¹ • m a : Chart) : ↥tgt.algebra) = (χ a)⁻¹ • (m a : ↥tgt.algebra) := rfl
      rw [h3, map_smul, hm a, smul_smul, inv_mul_cancel₀ (hχ a), one_smul]
      simp
    have h4 := hmono _ _ _ _ h2 s
    rw [map_smul, TwistSeries.coeff_smul] at h4
    rw [← mul_right_inj' (inv_ne_zero (hχ a)), h4, novikovSeries_def, familySeries_coeff]
    by_cases hs : s = (((q a).val, k a), 0)
    · have h5 : s ∈ (familyTwist θ A hA).K ∧ (familyTwist θ A hA).good s := by
        rw [familyTwist_mem_K, familyTwist_good, hs]
        exact ⟨hexA a, fun j _ => Nat.zero_le _⟩
      rw [ite_eq_left ⟨hs, fun j _ => Nat.zero_le _⟩, ite_eq_left h5, ite_eq_left hs,
        inv_mul_cancel₀ (hχ a)]
    · rw [ite_eq_right fun h => hs h.1, ite_eq_right hs, ite_self, mul_zero]
  obtain ⟨t₀, ht₀⟩ := chart_twistHom_coeff_hasSum tgt e bound hb0 hsup θ A hA Ψ hΨ hx s
  have hfs : (Function.support fun a => c a *
      (novikovSeries θ A hA (fun a => ((q a).val, k a)) χ a).coeff s).Finite :=
    (hfib s.1).subset fun a ha => (congrArg Prod.fst
      (novikovSeries_coeff_ne_zero θ A hA _ χ a s (right_ne_zero_of_mul ha))).symm
  rw [ht₀ (t₀ ∪ hfs.toFinset) Finset.subset_union_left,
    finsum_eq_sum_of_support_subset (s := t₀ ∪ hfs.toFinset) _ (by
      rw [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Set.subset_union_right)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, TwistSeries.coeff_smul, h1 a s]

open scoped Classical in
/-- A family of coefficients of one bidegree on the pole cone gives an element of the chart whose
coefficients under the twist map are the family. -/
theorem exists_chart_element_of_family
    [UniformSpace Chart] [IsUniformAddGroup Chart] [IsTopologicalRing Chart] [T2Space Chart]
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hθ : ∀ j, θ j = 2 - (d (e j) : ℤ)) (hdegC : ∀ q, Even (degC q))
    (hmono : ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      chartAlgEquiv tgt (x : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ s, (Ψ x).coeff s = if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0)
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : Chart), (Ψ x).coeff s = 0)
    (δ : ℝ) (hδ : 0 < δ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    (w : ℤ) (hc : ∀ p, IsComplete (Gr (w, p) : Set Chart))
    (c : (Λ × ℤ) × (J →₀ ℕ) → ℂ) (hcA : ∀ s, s ∉ A → c s = 0)
    (hdeg : ∀ a : ℤ × ↥QW × (J →₀ ℕ), c ((a.2.1.val, a.1), a.2.2) ≠ 0 →
      degC a.2.1 - 2 * a.1 + (a.2.2.sum fun j n => (n : ℤ) * θ j) = w) :
    ∃ x ∈ Gr (w, (w : ZMod 2)),
      Ψ x = TwistSeries.ofFun (familyTwist θ A hA) c ∧
      ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart,
        (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
          c ((a.2.1.val, a.1), a.2.2) •
            degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
        HasSum f x := by
  have hcone : ∀ a : ℤ × ↥QW × (J →₀ ℕ), c ((a.2.1.val, a.1), a.2.2) ≠ 0 →
      -(bound a.2.1.val a.2.2 : ℤ) ≤ a.1 := by
    intro a ha
    by_contra h
    exact ha (hcA _ fun h' => h ((hAmem _).mp h').2)
  obtain ⟨x, hxG, f, hf, hx⟩ := exists_chart_family_sum tgt e bound hb0 hsup δ hδ I hI hB hfin w
    (w : ZMod 2) (hc _) (fun a => c ((a.2.1.val, a.1), a.2.2)) hcone
    (fun a ha => by
      rw [← hdeg a ha]
      congr 1
      exact Finsupp.sum_congr fun j _ => by rw [hθ])
    (fun a ha => by
      have h1 := hdeg a ha
      obtain ⟨y, hy⟩ := hdegC a.2.1
      have h2 : (a.2.2.sum fun j n => (n : ℤ) * θ j) =
          2 * (a.2.2.sum fun _ n => (n : ℤ)) - ((a.2.2.sum fun j n => n * d (e j) : ℕ) : ℤ) := by
        simp only [Finsupp.sum, Finset.mul_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, hθ]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      have h3 : ((a.2.2.sum fun j n => n * d (e j) : ℕ) : ℤ) =
          w + 2 * (y - a.1 + (a.2.2.sum fun _ n => (n : ℤ)) - w) := by
        rw [h2, hy] at h1
        linarith
      have h4 := congrArg (Int.cast : ℤ → ZMod 2) h3
      have h5 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [Int.cast_add, Int.cast_mul, h5, zero_mul, add_zero, Int.cast_natCast] at h4
      exact h4)
  refine ⟨x, hxG, TwistSeries.ext_of_mem fun s hK hg => ?_, f, hf, hx⟩
  have hq := ((hAmem s).mp ((familyTwist_mem_K θ A hA s).mp hK)).1
  rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨hK, hg⟩]
  exact chart_twistHom_coeff_family tgt e bound hb0 hsup θ A hA Ψ hmono hΨ _ f hf hx
    (s.1.2, ⟨s.1.1, hq⟩, s.2) ((familyTwist_good θ A hA s).mp hg)

end HodgeAtoms
