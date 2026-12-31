module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_twist_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_family_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_homogeneous_sum
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group

public noncomputable section
open Filter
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

variable (θ : Lex (Fin N × ℕ) → ℤ) (hθ : ∀ j, Odd (θ j) ↔ Odd (d (e j)))
    (A : AddSubmonoid ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)))
    (hAmem : ∀ x, x ∈ A ↔ x.1.1 ∈ QW ∧ -(bound x.1.1 x.2 : ℤ) ≤ x.1.2)
    (hA : ∀ x ∈ A, {fs : List ((Λ × ℤ) × (Lex (Fin N × ℕ) →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (Ψ : ↥(chartSubalgebra tgt e bound hb0 hsup) →ₐ[ℂ] TwistSeries (familyTwist θ A hA)) (ε : (Lex (Fin N × ℕ) →₀ ℕ) → ℂ)
    (hε : ∀ m, ε m ≠ 0)
    (hcoef : ∀ (x : ↥(chartSubalgebra tgt e bound hb0 hsup)) (i : ((ℕ × ℤ) × ↥QW) × (({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) × ({a : {a : ℕ // 0 < a} // Odd (d a)} →₀ ℕ))), i.1.1.1 = 0 → (∀ a, i.2.2 a ≤ 1) →
      chartCoeffHom tgt i (x : ↥tgt.algebra) =
        ε (chartBulkToM e i.2) * (Ψ x).coeff ((i.1.2.val, i.1.1.2), chartBulkToM e i.2))

include hθ hAmem hcoef in
/-- A nonzero coefficient of the twist map is read by a coefficient functional of the chart. -/
theorem chart_twistHom_index (s : (Λ × ℤ) × (J →₀ ℕ))
    (hs : s ∈ A ∧ ∀ j, Odd (θ j) → s.2 j ≤ 1) :
    ∃ i : CIdx[↥QW,d], i.1.1.1 = 0 ∧ (∀ a, i.2.2 a ≤ 1) ∧ i.1.1.2 = s.1.2 ∧ i.1.2.val = s.1.1 ∧
      chartBulkToM e i.2 = s.2 ∧
      ∀ x : Chart, chartCoeffHom tgt i (x : ↥tgt.algebra) = ε s.2 * (Ψ x).coeff s := by
  obtain ⟨b, hb, hm⟩ := exists_chartBulkToM_eq (d := d) e s.2 fun j hj => hs.2 j ((hθ j).mpr hj)
  have hq := ((hAmem s).mp hs.1).1
  refine ⟨(((0, s.1.2), ⟨s.1.1, hq⟩), b), rfl, hb, rfl, rfl, hm, fun x => ?_⟩
  rw [hcoef x _ rfl hb]
  show ε (chartBulkToM e b) * (Ψ x).coeff ((s.1.1, s.1.2), chartBulkToM e b) = _
  rw [hm]

include hθ hAmem hε hcoef in
/-- Each coefficient of the twist map vanishes near zero. -/
theorem chart_twistHom_eventually_zero [TopologicalSpace Chart]
    (δ : ℝ) (hδ : 0 < δ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (s : (Λ × ℤ) × (J →₀ ℕ)) : ∀ᶠ x in 𝓝 (0 : Chart), (Ψ x).coeff s = 0 := by
  by_cases hs : s ∈ A ∧ ∀ j, Odd (θ j) → s.2 j ≤ 1
  · obtain ⟨i, -, -, -, -, -, hi⟩ :=
      chart_twistHom_index tgt e bound hb0 hsup θ hθ A hAmem hA Ψ ε hcoef s hs
    obtain ⟨n, hn⟩ := exists_nat_gt (chartIndexWeight wt e bound i / δ)
    refine hB.eventually_iff.mpr ⟨n, trivial, fun x hx => ?_⟩
    have h0 : chartCoeffHom tgt i (x : ↥tgt.algebra) = 0 := by
      by_contra h
      exact absurd ((hI n x).mp hx i h) (not_le.mpr ((div_lt_iff₀ hδ).mp hn))
    rw [hi x] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hε _)
  · exact Eventually.of_forall fun x => (Ψ x).coeff_eq_zero s fun h =>
      hs ⟨(familyTwist_mem_K θ A hA s).mp h.1, (familyTwist_good θ A hA s).mp h.2⟩

/-- A coefficient of the twist map at a convergent sum is a finite sum of coefficients. -/
theorem chart_twistHom_coeff_hasSum [TopologicalSpace Chart] [IsTopologicalAddGroup Chart]
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : Chart), (Ψ x).coeff s = 0)
    {D : Type*} {f : D → Chart} {x : Chart} (hf : HasSum f x) (s : (Λ × ℤ) × (J →₀ ℕ)) :
    ∃ t₀ : Finset D, ∀ t, t₀ ⊆ t → (Ψ x).coeff s = ∑ a ∈ t, (Ψ (f a)).coeff s := by
  have h1 : Tendsto (fun t : Finset D => x - ∑ a ∈ t, f a) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : Finset D => ∑ a ∈ t, f a) atTop (𝓝 x) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using hf
    simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub h0
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (h1.eventually (hΨ s))
  refine ⟨t₀, fun t ht => ?_⟩
  have h2 : TwistSeries.coeffHom _ s (Ψ (x - ∑ a ∈ t, f a)) = 0 := by
    rw [TwistSeries.coeffHom_apply]
    exact ht₀ t ht
  rw [map_sub, map_sub, map_sum, map_sum, sub_eq_zero] at h2
  simpa only [TwistSeries.coeffHom_apply] using h2

open scoped Classical in
/-- The coefficients of a convergent sum of multiples of sorted monomials are the multipliers. -/
theorem chart_twistHom_coeff_family [TopologicalSpace Chart] [IsTopologicalAddGroup Chart]
    (hmono : ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      chartAlgEquiv tgt (x : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ s, (Ψ x).coeff s = if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0)
    (hΨ : ∀ s, ∀ᶠ x in 𝓝 (0 : Chart), (Ψ x).coeff s = 0)
    (c : ℤ × ↥QW × (J →₀ ℕ) → ℂ) (f : ℤ × ↥QW × (J →₀ ℕ) → Chart)
    (hf : ∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
      c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2])
    {x : Chart} (hx : HasSum f x) (a : ℤ × ↥QW × (J →₀ ℕ))
    (ha : ∀ j, Odd (θ j) → a.2.2 j ≤ 1) :
    (Ψ x).coeff ((a.2.1.val, a.1), a.2.2) = c a := by
  have hcf : ∀ (b : ℤ × ↥QW × (J →₀ ℕ)) s, (Ψ (f b)).coeff s =
      if s = ((b.2.1.val, b.1), b.2.2) ∧ ∀ j, Odd (θ j) → b.2.2 j ≤ 1 then c b else 0 := by
    intro b s
    by_cases h0 : c b = 0
    · have h1 : f b = 0 := by
        apply Subtype.ext
        apply (chartAlgEquiv tgt).injective
        rw [hf b, h0, zero_smul]
        exact (map_zero _).symm
      rw [h1, map_zero, TwistSeries.coeff_zero, h0, ite_self]
    · have h1 : chartAlgEquiv tgt (((c b)⁻¹ • f b : Chart) : ↥tgt.algebra) =
          degreewiseCompletionCanonicalMap tgt.quotData raw[b.1,b.2.1,b.2.2] := by
        have h2 : (((c b)⁻¹ • f b : Chart) : ↥tgt.algebra) = (c b)⁻¹ • (f b : ↥tgt.algebra) := rfl
        rw [h2, map_smul, hf b, smul_smul, inv_mul_cancel₀ h0, one_smul]
      have h3 := hmono _ _ _ _ h1 s
      rw [map_smul, TwistSeries.coeff_smul] at h3
      rw [← mul_right_inj' (inv_ne_zero h0), h3, mul_ite, inv_mul_cancel₀ h0, mul_zero]
  obtain ⟨t₀, ht₀⟩ := chart_twistHom_coeff_hasSum tgt e bound hb0 hsup θ A hA Ψ hΨ hx
    ((a.2.1.val, a.1), a.2.2)
  rw [ht₀ (insert a t₀) (Finset.subset_insert _ _), Finset.sum_eq_single a]
  · rw [hcf, ite_eq_left ⟨rfl, ha⟩]
  · intro b _ hba
    rw [hcf, ite_eq_right]
    rintro ⟨h, -⟩
    refine hba (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (congrArg (fun y : (Λ × ℤ) × (J →₀ ℕ) => y.1.2) h).symm
    · exact Subtype.ext (congrArg (fun y : (Λ × ℤ) × (J →₀ ℕ) => y.1.1) h).symm
    · exact (congrArg (fun y : (Λ × ℤ) × (J →₀ ℕ) => y.2) h).symm
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

include hcoef in
/-- The twist map is injective. -/
theorem chart_twistHom_injective : Function.Injective Ψ := by
  refine (injective_iff_map_eq_zero Ψ).mpr fun x hx => ?_
  apply Subtype.ext
  refine chartCoeffHom_separation tgt _ fun i => ?_
  by_cases h1 : ∀ a, i.2.2 a ≤ 1
  · by_contra h
    have h2 := (chartAllowed_mem_iff e bound hb0 hsup i).mp
      ((mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mp x.2 i h)
    refine h ?_
    rw [hcoef x i h2.1 h1, hx, TwistSeries.coeff_zero, mul_zero]
  · exact chartCoeffHom_apply_of_not_le_one tgt i _ h1

include hθ hAmem hε hcoef in
/-- Every homogeneous element of the chart is the convergent sum of its coefficients times the
sorted monomials. -/
theorem chart_homogeneous_eq_sum
    [UniformSpace Chart] [IsUniformAddGroup Chart] [IsTopologicalRing Chart] [T2Space Chart]
    (hmono : open scoped Classical in ∀ (x : Chart) (k : ℤ) (q : ↥QW) (m : J →₀ ℕ),
      chartAlgEquiv tgt (x : ↥tgt.algebra) =
        degreewiseCompletionCanonicalMap tgt.quotData raw[k,q,m] →
      ∀ s, (Ψ x).coeff s = if s = ((q.val, k), m) ∧ ∀ j, Odd (θ j) → m j ≤ 1 then 1 else 0)
    (δ : ℝ) (hδ : 0 < δ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    (w : ℤ) (p : ZMod 2) (hc : IsComplete (Gr (w, p) : Set Chart)) (x : Chart)
    (hx : x ∈ Gr (w, p)) :
    ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart,
      (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        (Ψ x).coeff ((a.2.1.val, a.1), a.2.2) •
          degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
      HasSum f x := by
  classical
  let c : ℤ × ↥QW × (J →₀ ℕ) → ℂ := fun a => (Ψ x).coeff ((a.2.1.val, a.1), a.2.2)
  have hsupp : ∀ a, c a ≠ 0 → ((a.2.1.val, a.1), a.2.2) ∈ A ∧ ∀ j, Odd (θ j) → a.2.2 j ≤ 1 :=
    fun a ha => by
      by_contra h
      exact ha ((Ψ x).coeff_eq_zero _ fun h' =>
        h ⟨(familyTwist_mem_K θ A hA _).mp h'.1, (familyTwist_good θ A hA _).mp h'.2⟩)
  have hdeg : ∀ a, c a ≠ 0 →
      degC a.2.1 - 2 * a.1 + (a.2.2.sum fun j n => (n : ℤ) * (2 - (d (e j) : ℤ))) = w ∧
      ((a.2.2.sum fun j n => n * d (e j) : ℕ) : ZMod 2) = p := by
    intro a ha
    obtain ⟨i, h0, h1, hk, hq, hm, hi⟩ := chart_twistHom_index tgt e bound hb0 hsup θ hθ A hAmem hA
      Ψ ε hcoef ((a.2.1.val, a.1), a.2.2) (hsupp a ha)
    have h2 : chartIndexDegree degC i = (w, p) := by
      by_contra hne
      have h3 := chartCoeffHom_eq_zero_of_mem_grading_ne tgt (chartAmbientStructure_actual tgt)
        ((mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp hx) hne
      rw [hi x] at h3
      exact ha ((mul_eq_zero.mp h3).resolve_left (hε _))
    have h4 := monomialBidegree_chartBulkToM e i.2 h1
    rw [hm] at h4
    have hq' : i.1.2 = a.2.1 := Subtype.ext hq
    have h5 : chartIndexDegree degC i = (2 * (i.1.1.1 : ℤ) - 2 * i.1.1.2 + degC i.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree d (i.2.1, i.2.2.support)).1,
        ((i.2.2.support).card : ZMod 2)) := by
      rw [chartIndexDegree_apply]
    have h6 : (CountableSuperPolynomialAlgebra.monomialBidegree d (i.2.1, i.2.2.support)).2 =
        ((i.2.2.support).card : ZMod 2) := rfl
    rw [h2, ← h6, h4] at h5
    refine ⟨?_, (congrArg Prod.snd h5).symm⟩
    have h7 := congrArg Prod.fst h5
    simp only [h0, hq', hk] at h7
    rw [h7]
    push_cast
    ring
  obtain ⟨y, -, f, hf, hy⟩ := exists_chart_family_sum tgt e bound hb0 hsup δ hδ I hI hB hfin w p hc c
    (fun a ha => ((hAmem _).mp (hsupp a ha).1).2) (fun a ha => (hdeg a ha).1)
    (fun a ha => (hdeg a ha).2)
  have hΨ := chart_twistHom_eventually_zero tgt e bound hb0 hsup θ hθ A hAmem hA Ψ ε hε hcoef
    δ hδ I hI hB
  have hxy : y = x := by
    refine chart_twistHom_injective tgt e bound hb0 hsup θ A hA Ψ ε hcoef ?_
    refine TwistSeries.ext_of_mem fun s hK hg => ?_
    have hq := ((hAmem s).mp ((familyTwist_mem_K θ A hA s).mp hK)).1
    exact chart_twistHom_coeff_family tgt e bound hb0 hsup θ A hA Ψ hmono hΨ c f hf hy
      (s.1.2, ⟨s.1.1, hq⟩, s.2) ((familyTwist_good θ A hA s).mp hg)
  exact ⟨f, hf, hxy ▸ hy⟩

end HodgeAtoms
