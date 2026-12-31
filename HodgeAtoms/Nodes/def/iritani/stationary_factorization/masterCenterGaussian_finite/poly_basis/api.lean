module

public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyMonomial
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.sorted
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family

public noncomputable section

open scoped Classical

namespace HodgeAtoms.QRR

/-- Any complex algebra homomorphism from `Poly Γ w` to the signed series ring on the effective
monomial cone that sends `λ⁻ⁿ Q^d` and `x_j` to the corresponding delta series sends every
polynomial basis element `polyBasis Γ w ((n, d), (a, s))` with matching exponent `m` to the delta
series at `(coord (n, d), m)`. -/
theorem polyFamilyEvaluation_basis
    {Γ J Lam : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup Lam]
    (w : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : (ℕ × Γ) →+ Lam)
    (hcoord : ∀ d, coord d ∈ Eff)
    (F : Poly Γ w →ₐ[ℂ] TwistSeries (familyTwist w (effMonomialCone (BW := J) Eff) hEff))
    (hmon : ∀ (n : ℕ) (d : Γ), F (polyMonomial Γ w n d) =
      familySeries w (effMonomialCone Eff) hEff
        (fun s => if s = (coord (n, d), 0) then 1 else 0))
    (hvar : ∀ j : J, F (polyVar Γ w j) =
      familySeries w (effMonomialCone Eff) hEff
        (fun s => if s = (0, Finsupp.single j 1) then 1 else 0))
    (n : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u, h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u, h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    F (polyBasis Γ w ((n, d), (a, s))) =
      familySeries w (effMonomialCone Eff) hEff
        (fun t => if t = (coord (n, d), m) then 1 else 0) := by
  have hfactor : polyBasis Γ w ((n, d), (a, s)) =
      polyMonomial Γ w n d * polyBasis Γ w ((0, 0), (a, s)) := by
    symm
    rw [polyBasis_eq_prod, polyBasis_eq_prod, ← mul_assoc, polyMonomial_mul, add_zero, add_zero]
    rfl
  let g : J → TwistSeries (familyTwist w (effMonomialCone (BW := J) Eff) hEff) :=
    fun j => familySeries w (effMonomialCone Eff) hEff
      (fun t => if t = (0, Finsupp.single j 1) then 1 else 0)
  have hprod : ∀ l : List J,
      (l.map (fun j => g j ^ m j)).prod =
        ((l.flatMap (fun j => List.replicate (m j) j)).map g).prod := by
    intro l
    induction l with
    | nil => simp
    | cons u tl ih =>
      simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, ih]
  have hpair : ∀ l : List J, l.Pairwise (· ≤ ·) →
      (l.flatMap (fun j => List.replicate (m j) j)).Pairwise (· ≤ ·) := by
    intro l hl
    induction l with
    | nil => simp
    | cons u tl ih =>
      rw [List.pairwise_cons] at hl
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl u)), ih hl.2, ?_⟩
      intro x hx y hy
      rw [List.mem_replicate] at hx
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hyb⟩ := hy
      rw [List.mem_replicate] at hyb
      rw [hx.2, hyb.2]
      exact hl.1 b hb
  have hcount : ∀ l : List J, l.Nodup → ∀ j : J,
      (l.flatMap (fun i => List.replicate (m i) i)).count j = if j ∈ l then m j else 0 := by
    intro l hl j
    induction l with
    | nil => simp
    | cons u tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
      by_cases hju : j = u
      · subst j
        simp [hl.1]
      · simp [hju, Ne.symm hju]
  let L : List J := (m.support.sort (· ≤ ·)).flatMap (fun j => List.replicate (m j) j)
  have hLpair : L.Pairwise (· ≤ ·) := hpair _ (Finset.pairwise_sort m.support (· ≤ ·))
  have htof : Multiset.toFinsupp (L : Multiset J) = m := by
    ext j
    rw [Multiset.toFinsupp_apply, Multiset.coe_count,
      hcount _ (Finset.sort_nodup m.support (· ≤ ·)) j]
    simp only [Finset.mem_sort, Finsupp.mem_support_iff]
    by_cases h0 : m j = 0 <;> simp [h0]
  have hmap : ((m.support.sort (· ≤ ·)).map fun j => polyVar Γ w j ^ m j).map F =
      (m.support.sort (· ≤ ·)).map fun j => g j ^ m j := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    change F (polyVar Γ w j ^ m j) = g j ^ m j
    rw [map_pow, hvar j]
  rw [hfactor, map_mul, hmon n d, polyBasis_eq_sorted_prod w m a s ha hs, map_list_prod, hmap,
    hprod]
  change familySeries w (effMonomialCone Eff) hEff
        (fun t => if t = (coord (n, d), 0) then 1 else 0) *
      (L.map g).prod =
    familySeries w (effMonomialCone Eff) hEff
      (fun t => if t = (coord (n, d), m) then 1 else 0)
  rw [familySeries_delta_mul_vars_eq w Eff hEff (hcoord (n, d)) L hLpair, htof]

end HodgeAtoms.QRR
