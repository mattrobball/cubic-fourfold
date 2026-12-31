module

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_reindex_aux
import TauCeti.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.List.Zip

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The star product `ζ ⋆_τ v` is carried along an injective increasing map of the variable types,
acting on the bulk monomials by `Finsupp.mapDomain` and leaving the exponents of the curve classes
unchanged. -/
theorem bulkStarFamily_mapDomain
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [LinearOrder K] [LinearOrder J]
    (ι : K ↪ J) (hι : StrictMono ι)
    (theta : K → ℤ) (theta' : J → ℤ) (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k))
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
    (τ : L → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ' : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hτ : ∀ l m, τ' l (Finsupp.mapDomain ι m) = τ l m)
    (hτ0 : ∀ l n, (¬ ∃ m, Finsupp.mapDomain ι m = n) → τ' l n = 0)
    (hv : ∀ l m, v' l (Finsupp.mapDomain ι m) = v l m)
    (hv0 : ∀ l n, (¬ ∃ m, Finsupp.mapDomain ι m = n) → v' l n = 0)
    (t : ℤ) (t' : ℤ) (ht : Odd t' ↔ Odd t)
    (ζ : L → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ζ' : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hζ : ∀ l m, ζ' l (Finsupp.mapDomain ι m) = ζ l m)
    (hζ0 : ∀ l n, (¬ ∃ m, Finsupp.mapDomain ι m = n) → ζ' l n = 0)
    (l : L) (m : K →₀ ℕ) :
    bulkStarFamily Y theta' exponent character b deg B cor τ' t' ζ' v' l (Finsupp.mapDomain ι m) =
      bulkStarFamily Y theta exponent character b deg B cor τ t ζ v l m := by
  let C := effectiveNumericalCurveClasses Y.structureMap
  let M := K →₀ ℕ
  let M' := J →₀ ℕ
  let g : L × M →+ L × M' := (AddMonoidHom.id L).prodMap (Finsupp.mapDomain.addMonoidHom ι)
  have hg : Function.Injective g := fun x y h =>
    Prod.ext (congrArg (fun q : L × M' => q.1) h)
      (Finsupp.mapDomain_injective ι.injective (congrArg (fun q : L × M' => q.2) h))
  let ιq : C × (L × M) × (L × M) × List (L × M) × (Fin N →₀ ℕ) × Fin N × ℕ →
      C × (L × M') × (L × M') × List (L × M') × (Fin N →₀ ℕ) × Fin N × ℕ :=
    fun q => (q.1, g q.2.1, g q.2.2.1, q.2.2.2.1.map g, q.2.2.2.2)
  have hιq : Function.Injective ιq := by
    rintro ⟨d, ψ, χ, Λ, r⟩ ⟨d', ψ', χ', Λ', r'⟩ h
    simp only [ιq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h2' : ψ = ψ' := hg h2
    have h3' : χ = χ' := hg h3
    have h4' : Λ = Λ' := List.map_injective_iff.mpr hg h4
    rw [h1, h2', h3', h4', h5]
  -- the summand of the new star product at a total index
  let S : L × M' → C × (L × M') × (L × M') × List (L × M') × (Fin N →₀ ℕ) × Fin N × ℕ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := fun x s =>
    if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = x ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign theta' t' deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ' p.1.1 p.1.2)) p.2).prod *
        (b.repr (ζ' s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v' s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0
  have hK : ∀ l' m', bulkStarFamily Y theta' exponent character b deg B cor τ' t' ζ' v' l' m' =
      ∑ᶠ q, S (l', m') q := fun l' m' =>
    bulkStarFamily_def Y theta' exponent character b deg B cor τ' t' ζ' v' l' m'
  have hsupp : ∀ x q, S x q ≠ 0 → ∃ q₀, ιq q₀ = q := by
    rintro x ⟨d, ψ, χ, Λ, P, i, k⟩ hq
    have hc : (exponent d, 0) + ψ + χ + Λ.sum = x ∧
        (P.toMultiset.sort (· ≤ ·)).length = Λ.length := by
      by_contra hc
      exact hq (if_neg hc)
    have hval := fun h0 => hq ((if_pos hc).trans h0)
    have h1 := left_ne_zero_of_smul hval
    have h2 := right_ne_zero_of_smul hval
    have hψ : v' ψ.1 ψ.2 ≠ 0 := fun h => h2 (by
      show Polynomial.monomial k (bulkProdOrd Y b _ B cor _ _ ((v' ψ.1 ψ.2).coeff k) d P) = 0
      rw [h, Polynomial.coeff_zero, bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn, map_zero])
    have hχ : ζ' χ.1 χ.2 ≠ 0 := fun h => right_ne_zero_of_mul h1 (by
      show b.repr (ζ' χ.1 χ.2) i = 0
      rw [h, map_zero, Finsupp.zero_apply])
    have himgψ : ∃ mm, Finsupp.mapDomain ι mm = ψ.2 := by
      by_contra hne
      exact hψ (hv0 ψ.1 ψ.2 hne)
    have himgχ : ∃ mm, Finsupp.mapDomain ι mm = χ.2 := by
      by_contra hne
      exact hχ (hζ0 χ.1 χ.2 hne)
    obtain ⟨mψ, hmψ⟩ := himgψ
    obtain ⟨mχ, hmχ⟩ := himgχ
    have hΛ : ∀ y ∈ Λ, ∃ mm, Finsupp.mapDomain ι mm = y.2 := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hy
      by_contra hne
      have hn' : n < (P.toMultiset.sort (· ≤ ·)).length := hc.2 ▸ hn
      have hmem : (Λ[n], (P.toMultiset.sort (· ≤ ·))[n]) ∈ Λ.zip (P.toMultiset.sort (· ≤ ·)) := by
        rw [List.mem_iff_getElem]
        exact ⟨n, by rw [List.length_zip]; exact lt_min hn hn', List.getElem_zip⟩
      have h3 : τ' Λ[n].1 Λ[n].2 ≠ 0 := fun h3 =>
        right_ne_zero_of_mul (left_ne_zero_of_mul h1) (List.prod_eq_zero (List.mem_map.mpr
          ⟨_, hmem, by rw [h3, map_zero, Finsupp.zero_apply]⟩))
      exact h3 (hτ0 Λ[n].1 Λ[n].2 hne)
    obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : List (L × M), Λ₀.map g = Λ := by
      choose! mm hmm using hΛ
      refine ⟨Λ.map fun y => (y.1, mm y), ?_⟩
      rw [List.map_map]
      refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
      show g (y.1, mm y) = y
      exact Prod.ext rfl (hmm y hy)
    refine ⟨(d, (ψ.1, mψ), (χ.1, mχ), Λ₀, P, i, k), ?_⟩
    show (d, g (ψ.1, mψ), g (χ.1, mχ), Λ₀.map g, P, i, k) = (d, ψ, χ, Λ, P, i, k)
    rw [show g (ψ.1, mψ) = ψ from Prod.ext rfl hmψ,
      show g (χ.1, mχ) = χ from Prod.ext rfl hmχ, hΛ₀]
  have hsum : ∀ q : C × (L × M) × (L × M) × List (L × M) × (Fin N →₀ ℕ) × Fin N × ℕ,
      (exponent (ιq q).1, (0 : J →₀ ℕ)) + (ιq q).2.1 + (ιq q).2.2.1 + (ιq q).2.2.2.1.sum =
        g ((exponent q.1, (0 : K →₀ ℕ)) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum) := by
    intro q
    have h1 : (q.2.2.2.1.map g).sum = g q.2.2.2.1.sum := (map_list_sum g _).symm
    have h2 : (exponent q.1, (0 : J →₀ ℕ)) = g (exponent q.1, (0 : K →₀ ℕ)) := by
      rw [show (g (exponent q.1, (0 : K →₀ ℕ))) = (exponent q.1, Finsupp.mapDomain ι 0) from rfl,
        Finsupp.mapDomain_zero]
    show (exponent q.1, (0 : J →₀ ℕ)) + g q.2.1 + g q.2.2.1 + (q.2.2.2.1.map g).sum =
      g ((exponent q.1, (0 : K →₀ ℕ)) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum)
    rw [h1, h2, map_add, map_add, map_add]
  rw [hK, finsum_eq_finsum_comp_of_support ιq hιq _ (hsupp (l, Finsupp.mapDomain ι m)),
    bulkStarFamily_def]
  refine finsum_congr fun q => ?_
  have hiff : (((exponent (ιq q).1, (0 : J →₀ ℕ)) + (ιq q).2.1 + (ιq q).2.2.1 + (ιq q).2.2.2.1.sum =
        (l, Finsupp.mapDomain ι m)) ∧
      ((ιq q).2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = (ιq q).2.2.2.1.length) ↔
      (((exponent q.1, (0 : K →₀ ℕ)) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum = (l, m)) ∧
        (q.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = q.2.2.2.1.length) := by
    refine and_congr ?_ ?_
    · rw [hsum q]
      have h1 : ((l, Finsupp.mapDomain ι m) : L × (J →₀ ℕ)) = g (l, m) := rfl
      rw [h1, hg.eq_iff]
    · show List.length (q.2.2.2.2.1.toMultiset.sort (· ≤ ·)) = List.length (q.2.2.2.1.map g) ↔ _
      rw [List.length_map]
  by_cases hc : (exponent q.1, (0 : K →₀ ℕ)) + q.2.1 + q.2.2.1 + q.2.2.2.1.sum = (l, m) ∧
      (q.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = q.2.2.2.1.length
  swap
  · rw [if_neg hc]
    exact if_neg fun h => hc (hiff.mp h)
  rw [if_pos hc]
  refine (if_pos (hiff.mpr hc)).trans ?_
  obtain ⟨d, ψ, χ, Λ, P, i, k⟩ := q
  have e1 : bulkStarFamilySign theta' t' deg (g ψ) (g χ) (Λ.map g) P =
      bulkStarFamilySign theta t deg ψ χ Λ P :=
    bulkStarFamilySign_mapDomain ι hι theta theta' hθ ht deg ψ χ Λ P
  have e2 : (((Λ.map g).zip (P.toMultiset.sort (· ≤ ·))).map
        fun p => (b.repr (τ' p.1.1 p.1.2)) p.2) =
        (Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2 := by
    rw [List.zip_map_left, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    show b.repr (τ' p.1.1 (Finsupp.mapDomain ι p.1.2)) p.2 = b.repr (τ p.1.1 p.1.2) p.2
    rw [hτ]
  have e3 : b.repr (ζ' (g χ).1 (g χ).2) i = b.repr (ζ χ.1 χ.2) i := by
    rw [show (g χ).1 = χ.1 from rfl, show (g χ).2 = Finsupp.mapDomain ι χ.2 from rfl, hζ]
  have e4 : (v' (g ψ).1 (g ψ).2).coeff k = (v ψ.1 ψ.2).coeff k := by
    rw [show (g ψ).1 = ψ.1 from rfl, show (g ψ).2 = Finsupp.mapDomain ι ψ.2 from rfl, hv]
  show (character d * bulkStarFamilySign theta' t' deg (g ψ) (g χ) (Λ.map g) P *
        (((Λ.map g).zip (P.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ' p.1.1 p.1.2)) p.2).prod *
        b.repr (ζ' (g χ).1 (g χ).2) i) •
      Polynomial.monomial k
        (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) ((v' (g ψ).1 (g ψ).2).coeff k) d P) =
    (character d * bulkStarFamilySign theta t deg ψ χ Λ P *
        ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map
          fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        b.repr (ζ χ.1 χ.2) i) •
      Polynomial.monomial k
        (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b i) (decide (deg i % 2 = 1)) ((v ψ.1 ψ.2).coeff k) d P)
  rw [e1, e2, e3, e4]

end HodgeAtoms
