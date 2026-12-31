module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping_shift
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_change

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The parity label of a degree. -/
theorem odd_parityLabel (n : ℕ) :
    Odd (if decide (n % 2 = 1) then (1 : ℤ) else 0) ↔ Odd n := by
  rw [Nat.odd_iff]
  by_cases h : n % 2 = 1
  · rw [if_pos (decide_eq_true h)]
    exact iff_of_true odd_one h
  · rw [if_neg fun h' => h (of_decide_eq_true h')]
    exact iff_of_false (by decide) h

/-- If the coordinate of a class of a second homogeneous basis at a homogeneous basis element is
nonzero, the two degrees agree. -/
private theorem repr_ne_zero_degree_eq (Y : SmoothProjectiveComplexVariety)
    {N N' : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    (b' : Module.Basis (Fin N') ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg' : Fin N' → ℕ) (hb' : ∀ t, ∃ c, b' t = DirectSum.of _ (deg' t) c)
    (i : Fin N) (q : Fin N') (h : b'.repr (b i) q ≠ 0) : deg i = deg' q := by
  have h1 := bulkRepr_ne_zero_component_ne_zero Y b' deg' hb' (b i) q h
  obtain ⟨c, hc⟩ := hb i
  by_contra hne
  rw [hc] at h1
  exact h1 (DirectSum.of_eq_of_ne _ _ _ fun h => hne h.symm)

/-- The coordinates of a parity-homogeneous family have the parity of their label. -/
theorem repr_parity (Y : SmoothProjectiveComplexVariety) {L J : Type} [LinearOrder J]
    (theta : J → ℤ) (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    (i : Fin N) (s : L × (J →₀ ℕ)) (h : b.repr (τ s.1 s.2) i ≠ 0) :
    Odd (bulkOddExp theta s.2) ↔ Odd (if decide (deg i % 2 = 1) then (1 : ℤ) else 0) := by
  rw [odd_parityLabel, ← bulkOddExp_parity]
  exact (hparity s.1 s.2 (deg i) (bulkRepr_ne_zero_component_ne_zero Y b deg hb _ i h)).symm

/-- A family is the Fourier solution value of an input supported in a shift by a bulk monomial if
its coefficients are the grouped sums for one homogeneous basis, and vanish at the monomials which
repeat an odd bulk variable. -/
theorem ordinaryFourierSolutionValue_of_grouped
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0) (hτ00 : τ 0 0 = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (c₀ : J →₀ ℕ) (hvshift : ∀ l m, (l, m + c₀) ∉ A → v l m = 0)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {N₀ : ℕ} (b₀ : Module.Basis (Fin N₀) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg₀ : Fin N₀ → ℕ) (hb₀ : ∀ t, ∃ c, b₀ t = DirectSum.of _ (deg₀ t) c)
    (hgr : ∀ l m z, (∀ j, Odd (theta j) → m j ≤ 1) → out l m z =
      ∑ᶠ q : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N₀ × (Fin N₀ →₀ ℕ),
        if z ≤ (q.2.1 : ℤ) then
          (character q.1 * bulkFamilyProdList theta
            ((fun s : L × (J →₀ ℕ) => b₀.repr ((v s.1 s.2).coeff q.2.1) q.2.2.1) ::
              (q.2.2.2.toMultiset.sort (· ≤ ·)).map fun i s => b₀.repr (τ s.1 s.2) i)
              (l - exponent q.1, m)) •
            genusZeroFundamentalSolution B b₀ (fun j => decide (deg₀ j % 2 = 1)) cor (b₀ q.2.2.1)
              (decide (deg₀ q.2.2.1 % 2 = 1)) q.1 q.2.2.2 ((q.2.1 : ℤ) - z).toNat
        else 0)
    (hrep : ∀ l m z, (∃ j, Odd (theta j) ∧ 1 < m j) → out l m z = 0) :
    OrdinaryFourierSolutionValue Y theta exponent character τ v out := by
  rw [ordinaryFourierSolutionValue_def_rawTerm]
  refine ⟨B, cor, hIn, fun N b deg hb l m z => ?_⟩
  have hfin : ∀ l m z, (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m z)).Finite :=
    fun l m z => bulkRawTerm_support_finite Y theta exponent character b deg B cor τ v A hAfinite
      hexpMem hexpFibFinite hτsupp hτ00 c₀ (fun l m k h => by
        by_contra hA
        rw [hvshift l m hA, Polynomial.coeff_zero] at h
        exact h rfl) l m z
  refine ⟨hfin l m z, ?_⟩
  by_cases hm : ∀ j, Odd (theta j) → m j ≤ 1
  swap
  · push Not at hm
    refine (hrep l m z hm).trans (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
    rw [ordinaryFourierSolutionRawTerm_def]
    exact if_pos (Or.inr (Or.inr (Or.inr (Or.inr hm))))
  have h1 := ordinaryFourierSolutionValue_grouped_shift Y theta exponent character τ v
    (fun l m z => ∑ᶠ t, ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ v l m
      z t) A hAfinite hτsupp c₀ hvshift B cor b deg (fun l m z => ⟨hfin l m z, rfl⟩) l m z hm
  refine Eq.trans ?_ h1.symm
  rw [hgr l m z hm]
  have h2 := bulkGroupedSum_change theta A hAfinite c₀ exponent character b₀ b
    (fun k => if decide (deg₀ k % 2 = 1) then (1 : ℤ) else 0)
    (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
    (fun k => decide (deg₀ k % 2 = 1)) (fun k => decide (deg k % 2 = 1))
    (fun i => decide_eq_true_iff.trans (Nat.odd_iff.symm.trans (odd_parityLabel _).symm))
    (fun i => decide_eq_true_iff.trans (Nat.odd_iff.symm.trans (odd_parityLabel _).symm))
    (fun i q h => by rw [repr_ne_zero_degree_eq Y b₀ deg₀ hb₀ b deg hb i q h])
    (fun s => τ s.1 s.2)
    (fun i s h => repr_parity Y theta τ hparity b₀ deg₀ hb₀ i s h)
    (fun i s h => repr_parity Y theta τ hparity b deg hb i s h)
    B cor hIn.2.1 hexpMem hexpFibFinite (fun s hs => hτsupp s.1 s.2 hs) hτ00
    (fun k s => (v s.1 s.2).coeff k)
    (fun k s hs => by
      rw [one_smul] at hs
      show (v s.1 s.2).coeff k = 0
      rw [hvshift s.1 s.2 hs, Polynomial.coeff_zero])
    (fun s => ⟨(v s.1 s.2).natDegree + 1, fun k hk =>
      Polynomial.coeff_eq_zero_of_natDegree_lt hk⟩) l m z hm
  refine h2.trans (finsum_congr fun q => ?_)
  rw [bulkGroupedCoeff_def]

end HodgeAtoms
