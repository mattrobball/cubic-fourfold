module

public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_words
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

/-- A sum over words in finitely many letters, with the sign of moving the odd variables past the
classes, collects into the monomials in increasing order: the coefficient of a monomial is the
signed average over its orderings. -/
theorem sum_words_smul_eq_sum_superMonomial {B R W : Type*} [LinearOrder B] [Ring R] [Algebra ℂ R]
    [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]
    (ϑ : B → ℤ) (y : B → R) (odd : B → Bool) (hodd : ∀ b, odd b = true ↔ Odd (ϑ b))
    (hy : ∀ b b', y b * y b' = superSwapSign ϑ b b' • (y b' * y b))
    (U : Finset B) (ψ : R →ₗ[ℂ] ℂ) (u : R) (q : ℕ) (c : List B → W) :
    ((q.factorial : ℂ)⁻¹) • ∑ w : Fin q → U,
        ((-1 : ℂ) ^ (((List.ofFn fun j => (w j : B)).countP odd) *
            (((List.ofFn fun j => (w j : B)).countP odd) - 1) / 2) *
          ψ (u * (List.ofFn fun j => y (w j)).prod)) • c (List.ofFn fun j => (w j : B)) =
      ∑ᶠ e : B →₀ ℕ, if e.degree = q ∧ e.support ⊆ U then
        ψ (u * superMonomial y e) • descendantBulkCoefficient odd e c else 0 := by
  let val : U → B := fun b => (b : B)
  let ϑU : U → ℤ := fun b => ϑ (val b)
  let yU : U → R := fun b => y (val b)
  let oddU : U → Bool := fun b => odd (val b)
  let cU : List U → W := fun w => c (w.map val)
  letI : DecidableEq U := LinearOrder.toDecidableEq
  have hvalinj : Function.Injective val := fun a b h => Subtype.ext h
  have hvalmono : StrictMono val := by
    intro a b h
    exact h
  have hoddU : ∀ b : U, oddU b = true ↔ Odd (ϑU b) := fun b => hodd (val b)
  have hyU : ∀ b b' : U, yU b * yU b' = superSwapSign ϑU b b' • (yU b' * yU b) := by
    intro b b'
    simpa [yU, ϑU, val, superSwapSign_def] using hy (val b) (val b')
  have hlen_deg : ∀ {A : Type _} (f : A →₀ ℕ), f.toMultiset.toList.length = f.degree := by
    intro A f
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
    rfl
  have hmap_extend : ∀ P : U →₀ ℕ,
      Finsupp.mapDomain val P = Finsupp.extendDomain (P := fun b : B => b ∈ U) P := by
    intro P
    rw [Finsupp.extendDomain_eq_embDomain_subtype (P := fun b : B => b ∈ U) P,
      Finsupp.embDomain_eq_mapDomain (Function.Embedding.subtype (fun b : B => b ∈ U)) P]
    rfl
  have hsupp : ∀ P : U →₀ ℕ, (Finsupp.mapDomain val P).support ⊆ U := by
    intro P
    rw [Finsupp.mapDomain_support_of_injective hvalinj P]
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, -, rfl⟩
    exact a.2
  have hSuper : ∀ P : U →₀ ℕ,
      superMonomial y (Finsupp.mapDomain val P) = superMonomial yU P := by
    intro P
    have hsort : (Finsupp.mapDomain val P).toMultiset.sort (· ≤ ·) =
        (P.toMultiset.sort (· ≤ ·)).map val := by
      have h1 := Multiset.map_sort (s := P.toMultiset) (r := (· ≤ ·)) (r' := (· ≤ ·))
        (f := val) (fun a _ b _ => Iff.rfl)
      calc
        (Finsupp.mapDomain val P).toMultiset.sort (· ≤ ·)
            = (P.toMultiset.map val).sort (· ≤ ·) := by rw [Finsupp.toMultiset_map]
        _ = (P.toMultiset.sort (· ≤ ·)).map val := h1.symm
    calc
      superMonomial y (Finsupp.mapDomain val P)
          = (((Finsupp.mapDomain val P).toMultiset.sort (· ≤ ·)).map y).prod :=
              superMonomial_def y _
      _ = ((((P.toMultiset.sort (· ≤ ·)).map val).map y).prod) := by rw [hsort]
      _ = (((P.toMultiset.sort (· ≤ ·)).map yU).prod) := by
            rw [List.map_map]
            rfl
      _ = superMonomial yU P := (superMonomial_def yU P).symm
  have hDesc : ∀ P : U →₀ ℕ,
      descendantBulkCoefficient odd (Finsupp.mapDomain val P) c =
        descendantBulkCoefficient oddU P cU := by
    intro P
    exact descendantBulkCoefficient_mapDomain_strictMono val hvalmono odd P c
  let ψu : R →ₗ[ℂ] ℂ := ψ ∘ₗ LinearMap.mulLeft ℂ u
  have hψu : ∀ m : R, ψu m = ψ (u * m) := by
    intro m
    change (ψ ∘ₗ LinearMap.mulLeft ℂ u) m = ψ (u * m)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hterm : ∀ P ∈ bulkMonomials U q,
      ψ (u * superMonomial yU P) • descendantBulkCoefficient oddU P cU =
        ((q.factorial : ℂ)⁻¹) •
          ∑ w ∈ P.toMultiset.toList.permutations.toFinset,
            ((-1 : ℂ) ^ (w.countP oddU * (w.countP oddU - 1) / 2) *
              ψ (u * (w.map yU).prod)) • cU w := by
    intro P hP
    have hlen : P.toMultiset.toList.length = q := (mem_bulkMonomials q P).mp hP
    have h := superMonomial_smul_bulkCoefficient ϑU yU oddU hoddU hyU ψu P cU
    rw [hlen] at h
    simpa [hψu] using h
  have hRHS : ∑ P ∈ bulkMonomials U q,
      ψ (u * superMonomial yU P) • descendantBulkCoefficient oddU P cU =
    ((q.factorial : ℂ)⁻¹) • ∑ w : Fin q → U,
        ((-1 : ℂ) ^ (((List.ofFn fun j => (w j : B)).countP odd) *
            (((List.ofFn fun j => (w j : B)).countP odd) - 1) / 2) *
          ψ (u * (List.ofFn fun j => y (w j)).prod)) •
          c (List.ofFn fun j => (w j : B)) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
    congr 1
    rw [sum_bulkMonomials_words q (fun w : List U =>
      ((-1 : ℂ) ^ (w.countP oddU * (w.countP oddU - 1) / 2) *
        ψ (u * (w.map yU).prod)) • cU w)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hmap : (List.ofFn fun j : Fin q => (f j : B)) = (List.ofFn f).map val :=
      (List.map_ofFn (f := f) (g := val)).symm
    have hcount : (List.ofFn f).countP oddU =
        (List.ofFn fun j : Fin q => (f j : B)).countP odd := by
      rw [hmap]
      simp [oddU]
    have hprod : (List.ofFn f).map yU = List.ofFn fun j : Fin q => y (f j) := by
      simp [yU, val]
      rfl
    have hc : cU (List.ofFn f) = c (List.ofFn fun j : Fin q => (f j : B)) := by
      dsimp only [cU]
      rw [hmap]
    simp only [hcount, hprod, hc]
  let F : (B →₀ ℕ) → W := fun e =>
    if e.degree = q ∧ e.support ⊆ U then
      ψ (u * superMonomial y e) • descendantBulkCoefficient odd e c else 0
  let S : Finset (B →₀ ℕ) := (bulkMonomials U q).image (Finsupp.mapDomain val)
  have hsuppS : Function.support F ⊆ (S : Set (B →₀ ℕ)) := by
    intro e he
    have hne : F e ≠ 0 := he
    by_cases hcond : e.degree = q ∧ e.support ⊆ U
    · let P : U →₀ ℕ := Finsupp.subtypeDomain (fun b : B => b ∈ U) e
      have hPmap : Finsupp.mapDomain val P = e := by
        rw [hmap_extend P]
        exact Finsupp.extendDomain_subtypeDomain (P := fun b : B => b ∈ U) e hcond.2
      have hPdeg : P.degree = q := by
        rw [← Finsupp.degree_mapDomain val P, hPmap, hcond.1]
      have hPlen : P.toMultiset.toList.length = q := by
        rw [hlen_deg P, hPdeg]
      have hPmem : P ∈ bulkMonomials U q := (mem_bulkMonomials q P).mpr hPlen
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨P, hPmem, hPmap⟩)
    · dsimp only [F] at hne
      rw [if_neg hcond] at hne
      exact absurd rfl hne
  have hFmap : ∀ P ∈ bulkMonomials U q,
      F (Finsupp.mapDomain val P) =
        ψ (u * superMonomial yU P) • descendantBulkCoefficient oddU P cU := by
    intro P hP
    have hPdeg : P.degree = q := by
      rw [← hlen_deg P, (mem_bulkMonomials q P).mp hP]
    have hcond : (Finsupp.mapDomain val P).degree = q ∧
        (Finsupp.mapDomain val P).support ⊆ U := by
      refine ⟨?_, hsupp P⟩
      rw [Finsupp.degree_mapDomain, hPdeg]
    dsimp only [F]
    rw [if_pos hcond, hSuper P, hDesc P]
  have hsumS : (∑ᶠ e : B →₀ ℕ, F e) =
      ∑ P ∈ bulkMonomials U q, F (Finsupp.mapDomain val P) := by
    rw [finsum_eq_sum_of_support_subset F hsuppS]
    have hinj : Function.Injective
        (Finsupp.mapDomain val : (U →₀ ℕ) → (B →₀ ℕ)) :=
      Finsupp.mapDomain_injective hvalinj
    exact Finset.sum_image (f := F)
      (g := fun P : U →₀ ℕ => Finsupp.mapDomain val P)
      (s := bulkMonomials U q) hinj.injOn
  have hRHSrewrite :
      (∑ᶠ e : B →₀ ℕ, if e.degree = q ∧ e.support ⊆ U then
        ψ (u * superMonomial y e) • descendantBulkCoefficient odd e c else 0)
      = ∑ P ∈ bulkMonomials U q,
          ψ (u * superMonomial yU P) • descendantBulkCoefficient oddU P cU := by
    change (∑ᶠ e : B →₀ ℕ, F e) =
      ∑ P ∈ bulkMonomials U q,
        ψ (u * superMonomial yU P) • descendantBulkCoefficient oddU P cU
    rw [hsumS]
    exact Finset.sum_congr rfl hFmap
  rw [hRHSrewrite, hRHS]

end HodgeAtoms
