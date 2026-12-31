module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# A power of `f` in the span of elements covering `D₊(f)`

Let `A` be an `ℕ`-graded commutative ring, `f ∈ A_m` with `m > 0`, and `h_1, …, h_N` homogeneous
elements of positive degrees `e_i` such that every point of `D₊(f) ⊆ Proj A` lies outside some
`V(h_i)`. Then arbitrarily large powers `f ^ R` are combinations `Σ c_i h_i` with each `c_i`
homogeneous of degree `R m - e_i` (or zero when `e_i > R m`).

Every homogeneous prime containing the span of the `h_i` contains `f`: either it contains the
irrelevant ideal, which contains `f`, or it is a point of `Proj A`. So `f` lies in the radical of
that homogeneous ideal. Taking the degree `R m` component of `f ^ R = Σ a_i h_i` makes the
coefficients homogeneous.
-/

public section

open DirectSum

namespace HodgeAtoms

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.power_in_span"]
theorem proj_pow_mem_span_of_forall_not_mem {A σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {m : ℕ}
    (hm : 0 < m) {f : A} (hf : f ∈ 𝒜 m) {N : ℕ} (e : Fin N → ℕ) (_he : ∀ i, 0 < e i)
    (h : Fin N → A) (hh : ∀ i, h i ∈ 𝒜 (e i))
    (hcov : ∀ x : ProjectiveSpectrum 𝒜, f ∉ x.asHomogeneousIdeal →
      ∃ i, h i ∉ x.asHomogeneousIdeal) (R₀ : ℕ) :
    ∃ R ≥ R₀, ∃ c : Fin N → A, f ^ R = ∑ i, c i * h i ∧
      ∀ i, (e i ≤ R * m → c i ∈ 𝒜 (R * m - e i)) ∧ (R * m < e i → c i = 0) := by
  classical
  let J : Ideal A := Ideal.span (Set.range h)
  have hJ : J.IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ (by rintro _ ⟨i, rfl⟩; exact ⟨e i, hh i⟩)
  have hfirr : f ∈ HomogeneousIdeal.irrelevant 𝒜 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      decompose_of_mem_ne 𝒜 hf hm.ne']
  have hfrad : f ∈ J.radical := by
    rw [hJ.radical_eq, Submodule.mem_sInf]
    rintro P ⟨hPh, hJP, hPp⟩
    by_contra hfP
    let x : ProjectiveSpectrum 𝒜 := ⟨⟨P, hPh⟩, hPp, fun hle => hfP (hle hfirr)⟩
    obtain ⟨i, hi⟩ := hcov x hfP
    exact hi (hJP (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨n, hn⟩ := hfrad
  set R := max n R₀
  have hfR : f ^ R ∈ J := by
    have hle : n ≤ R := le_max_left _ _
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact J.mul_mem_left _ hn
  rw [Ideal.mem_span_range_iff_exists_fun] at hfR
  obtain ⟨a, ha⟩ := hfR
  have hfRm : f ^ R ∈ 𝒜 (R * m) := by
    simpa [smul_eq_mul] using SetLike.pow_mem_graded R hf
  refine ⟨R, le_max_right _ _,
    fun i => if e i ≤ R * m then (decompose 𝒜 (a i) (R * m - e i) : A) else 0, ?_, ?_⟩
  · have key := congrArg (GradedRing.proj 𝒜 (R * m)) ha
    rw [map_sum, GradedRing.proj_apply, decompose_of_mem_same 𝒜 hfRm] at key
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GradedRing.proj_apply, coe_decompose_mul_of_right_mem 𝒜 _ (hh i), ite_mul, zero_mul]
  · intro i
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · simp only [hle, if_true]
      exact SetLike.coe_mem _
    · simp only [not_le.mpr hlt, if_false]

end HodgeAtoms
