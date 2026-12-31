module

public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finprod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The star product `ζ ⋆_τ v` is carried along an injective additive change `φ` of the exponents,
where the section may in addition be shifted by `s` and scaled by `c`; it vanishes outside the image
of the shifted change. -/
theorem bulkStarFamily_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L L' J : Type} [AddCommGroup L] [AddCommGroup L'] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (t : ℤ) (ζ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (φ : L →+ L') (hφ : Function.Injective φ) (s : L') (c : ℂ)
    (T : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (V : L' → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hT : FourierCoefficientReindex φ τ T)
    (hV : FourierCoefficientReindex (fun l => φ l + s) (fun l m => c • v l m) V)
    (Z : L' → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hZv : ∀ l m, Z (φ l) m = ζ l m) (hZ0 : ∀ l' m, Z l' m ≠ 0 → ∃ l, φ l = l') :
    (∀ l m, bulkStarFamily Y theta (fun d => φ (exponent d)) character b deg B cor T t Z V (φ l + s) m =
      c • bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m) ∧
    ∀ l' m, (∀ l, φ l + s ≠ l') →
      bulkStarFamily Y theta (fun d => φ (exponent d)) character b deg B cor T t Z V l' m = 0 := by
  let C := effectiveNumericalCurveClasses Y.structureMap
  let M := J →₀ ℕ
  have hφs : Function.Injective fun l => φ l + s := fun l l' h => hφ (add_right_cancel h)
  have hTv : ∀ l m, T (φ l) m = τ l m := fourierCoefficientReindex_apply_of_injective hT hφ
  have hVv : ∀ l m, V (φ l + s) m = c • v l m := fourierCoefficientReindex_apply_of_injective hV hφs
  have hT0 : ∀ l' m, T l' m ≠ 0 → ∃ l, φ l = l' := by
    intro l' m h
    by_contra hne
    exact h (fourierCoefficientReindex_eq_zero hT l' m fun d hd => absurd ⟨d, hd⟩ hne)
  have hV0 : ∀ l' m, V l' m ≠ 0 → ∃ l, φ l + s = l' := by
    intro l' m h
    by_contra hne
    exact h (fourierCoefficientReindex_eq_zero hV l' m fun d hd => absurd ⟨d, hd⟩ hne)
  let g : L × M →+ L' × M := φ.prodMap (AddMonoidHom.id M)
  have hg : Function.Injective g := fun x y h =>
    Prod.ext (hφ (congrArg (fun q : L' × M => q.1) h)) (congrArg (fun q : L' × M => q.2) h)
  let ι : C × (L × M) × (L × M) × List (L × M) × (Fin N →₀ ℕ) × Fin N × ℕ →
      C × (L' × M) × (L' × M) × List (L' × M) × (Fin N →₀ ℕ) × Fin N × ℕ :=
    fun q => (q.1, g q.2.1 + (s, 0), g q.2.2.1, q.2.2.2.1.map g, q.2.2.2.2)
  have hι : Function.Injective ι := by
    rintro ⟨d, ψ, χ, Λ, r⟩ ⟨d', ψ', χ', Λ', r'⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h2' : ψ = ψ' := hg (add_right_cancel h2)
    have h3' : χ = χ' := hg h3
    have h4' : Λ = Λ' := List.map_injective_iff.mpr hg h4
    rw [h1, h2', h3', h4', h5]
  -- the summand of the new star product at a total index
  let K : L' × M → C × (L' × M) × (L' × M) × List (L' × M) × (Fin N →₀ ℕ) × Fin N × ℕ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := fun x s =>
    if (φ (exponent s.1), 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = x ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign theta t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (T p.1.1 p.1.2)) p.2).prod *
        (b.repr (Z s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((V s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0
  have hK : ∀ l' m, bulkStarFamily Y theta (fun d => φ (exponent d)) character b deg B cor T t Z V l' m =
      ∑ᶠ q, K (l', m) q := fun l' m =>
    bulkStarFamily_def Y theta (fun d => φ (exponent d)) character b deg B cor T t Z V l' m
  have hsupp : ∀ x q, K x q ≠ 0 → ∃ q₀, ι q₀ = q := by
    rintro x ⟨d, ψ, χ, Λ, P, i, k⟩ hq
    have hc : (φ (exponent d), 0) + ψ + χ + Λ.sum = x ∧
        (P.toMultiset.sort (· ≤ ·)).length = Λ.length := by
      by_contra hc
      exact hq (if_neg hc)
    have hval := fun h0 => hq ((if_pos hc).trans h0)
    have h1 := left_ne_zero_of_smul hval
    have h2 := right_ne_zero_of_smul hval
    have hψ : V ψ.1 ψ.2 ≠ 0 := fun h => h2 (by
      show Polynomial.monomial k (bulkProdOrd Y b _ B cor _ _ ((V ψ.1 ψ.2).coeff k) d P) = 0
      rw [h, Polynomial.coeff_zero, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
    have hχ : Z χ.1 χ.2 ≠ 0 := fun h => right_ne_zero_of_mul h1 (by
      show b.repr (Z χ.1 χ.2) i = 0
      rw [h, map_zero, Finsupp.zero_apply])
    have hΛ : ∀ y ∈ Λ, ∃ y₀, g y₀ = y := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hy
      have hn' : n < (P.toMultiset.sort (· ≤ ·)).length := hc.2 ▸ hn
      have hmem : (Λ[n], (P.toMultiset.sort (· ≤ ·))[n]) ∈ Λ.zip (P.toMultiset.sort (· ≤ ·)) := by
        rw [List.mem_iff_getElem]
        exact ⟨n, by rw [List.length_zip]; exact lt_min hn hn', List.getElem_zip⟩
      have h3 : T Λ[n].1 Λ[n].2 ≠ 0 := fun h3 =>
        right_ne_zero_of_mul (left_ne_zero_of_mul h1) (List.prod_eq_zero (List.mem_map.mpr
          ⟨_, hmem, by rw [h3, map_zero, Finsupp.zero_apply]⟩))
      obtain ⟨l, hl⟩ := hT0 _ _ h3
      exact ⟨(l, Λ[n].2), Prod.ext hl rfl⟩
    obtain ⟨lψ, hlψ⟩ := hV0 _ _ hψ
    obtain ⟨lχ, hlχ⟩ := hZ0 _ _ hχ
    obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : List (L × M), Λ₀.map g = Λ := by
      choose! k hk using hΛ
      refine ⟨Λ.map k, ?_⟩
      rw [List.map_map]
      exact (List.map_congr_left hk).trans (List.map_id _)
    refine ⟨(d, (lψ, ψ.2), (lχ, χ.2), Λ₀, P, i, k), ?_⟩
    have e1 : g (lψ, ψ.2) + (s, 0) = ψ := Prod.ext hlψ (add_zero _)
    have e2 : g (lχ, χ.2) = χ := Prod.ext hlχ rfl
    show (d, g (lψ, ψ.2) + (s, 0), g (lχ, χ.2), Λ₀.map g, P, i, k) = _
    rw [e1, e2, hΛ₀]
  have hsum : ∀ q : C × (L × M) × (L × M) × List (L × M) × (Fin N →₀ ℕ) × Fin N × ℕ,
      (φ (exponent (ι q).1), 0) + (ι q).2.1 + (ι q).2.2.1 + (ι q).2.2.2.1.sum =
        g ((exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum) + (s, 0) := by
    intro q
    have h1 : (q.2.2.2.1.map g).sum = g q.2.2.2.1.sum := (map_list_sum g _).symm
    have h2 : ((φ (exponent q.1), 0) : L' × M) = g (exponent q.1, 0) := rfl
    show (φ (exponent q.1), 0) + (g q.2.1 + (s, 0)) + g q.2.2.1 + (q.2.2.2.1.map g).sum = _
    rw [h1, h2, map_add, map_add, map_add]
    abel
  refine ⟨fun l m => ?_, fun l' m hl' => ?_⟩
  · rw [hK, finsum_eq_finsum_comp_of_support ι hι _ (hsupp (φ l + s, m)), bulkStarFamily_def,
      smul_finsum]
    refine finsum_congr fun q => ?_
    have hiff : ((φ (exponent (ι q).1), 0) + (ι q).2.1 + (ι q).2.2.1 + (ι q).2.2.2.1.sum =
          (φ l + s, m) ∧
        ((ι q).2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = (ι q).2.2.2.1.length) ↔
        ((exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum = (l, m) ∧
          (q.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = q.2.2.2.1.length) := by
      refine and_congr ?_ ?_
      · rw [hsum q]
        have h1 : ((φ l + s, m) : L' × M) = g (l, m) + (s, 0) := Prod.ext rfl (add_zero m).symm
        rw [h1, add_left_inj, hg.eq_iff]
      · show _ = (q.2.2.2.1.map g).length ↔ _
        rw [List.length_map]
    by_cases hc : (exponent q.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum = (l, m) ∧
        (q.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = q.2.2.2.1.length
    swap
    · rw [if_neg hc, smul_zero]
      exact if_neg fun h => hc (hiff.mp h)
    rw [if_pos hc]
    refine (if_pos (hiff.mpr hc)).trans ?_
    obtain ⟨d, ψ, χ, Λ, P, i, k⟩ := q
    have hΛs : (Λ.map g).map Prod.snd = Λ.map Prod.snd := by
      rw [List.map_map]
      rfl
    have e1 : bulkStarFamilySign theta t deg (g ψ + (s, 0)) (g χ) (Λ.map g) P =
        bulkStarFamilySign theta t deg ψ χ Λ P :=
      bulkStarFamilySign_congr theta t deg (ψ := ψ) (ψ' := g ψ + (s, 0)) (φ := χ) (φ' := g χ)
        (add_zero _) rfl hΛs P
    have e2 : (((Λ.map g).zip (P.toMultiset.sort (· ≤ ·))).map
        fun p => (b.repr (T p.1.1 p.1.2)) p.2) =
        (Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2 := by
      rw [List.zip_map_left, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      show b.repr (T (φ p.1.1) p.1.2) p.2 = _
      rw [hTv]
    have e3 : Z (g χ).1 (g χ).2 = ζ χ.1 χ.2 := hZv _ _
    have e4 : V (g ψ + (s, 0)).1 (g ψ + (s, 0)).2 = c • v ψ.1 ψ.2 := by
      have h0 : (g ψ + (s, 0)).2 = ψ.2 := add_zero _
      rw [h0]
      exact hVv _ _
    have e5 : bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor (b i)
        (decide (deg i % 2 = 1)) ((c • v ψ.1 ψ.2).coeff k) d P =
        c • bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor (b i)
          (decide (deg i % 2 = 1)) ((v ψ.1 ψ.2).coeff k) d P := by
      rw [Polynomial.coeff_smul, bulkProdOrd_right_sum Y B cor hIn b _ _ _ (c • _),
        bulkProdOrd_right_sum Y B cor hIn b _ _ _ ((v ψ.1 ψ.2).coeff k), Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]
    dsimp only [ι]
    rw [e1, e2, e3, e4, e5, ← Polynomial.smul_monomial, smul_comm]
  · rw [hK]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_contra hq
    obtain ⟨q₀, rfl⟩ := hsupp _ q hq
    have hc := by_contra fun hc => hq (if_neg hc)
    rw [hsum q₀] at hc
    exact hl' _ (congrArg (fun q : L' × M => q.1) hc.1)

end HodgeAtoms
