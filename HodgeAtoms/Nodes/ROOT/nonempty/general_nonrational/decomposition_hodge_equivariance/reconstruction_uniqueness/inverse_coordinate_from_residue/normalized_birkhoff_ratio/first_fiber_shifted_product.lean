module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.monomial_product_expansion
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For one ordered super monomial shifted by a Novikov class, its coefficient is the signed sum over lists with the prescribed labels, total class, bulk degree and Laurent exponent. -/
theorem firstFiber_shiftedProduct
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p,e,LaurentSeries ℂ))
    (d : D) (m : K →₀ ℕ) (k : ℤ) (q : D × (K →₀ ℕ)) (r : ℤ) :
    let W (l : List (K × (↥D × (K →₀ ℕ) × ℤ))) : ℂ :=
      if TauCeti.OddSquarefree p m ∧
          l.map Prod.fst = q.2.toMultiset.sort ∧
          q.1 + (l.map fun x => x.2.1).sum = d ∧
          (l.map fun x => x.2.2.1).sum = m ∧
          (l.map fun x => x.2.2.2).sum = k - r ∧
          ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0
      then ((bulkKoszulSign degree (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
      else 0
    (∑ᶠ l, W l) =
      ((((TauCeti.NovikovSeries.single q.1 1) *
        ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m).coeff (k - r) := by
  classical
  dsimp only
  rw [monomial_sortedList_eq u q.2]
  have hdeg : ∀ i, Odd (degree i) ↔ p i = 1 := fun i => by
    rw [← hp i]
    exact ZMod.intCast_eq_one_iff_odd.symm
  by_cases hm : TauCeti.OddSquarefree p m
  · by_cases hd : ∃ h : ↥D, q.1 + h = d
    · obtain ⟨h, hh⟩ := hd
      subst d
      have : IsLeftCancelAdd ↥D := ⟨fun a => by
        change ∀ b c : ↥D, a + b = a + c → b = c
        intro b c hbc
        apply Subtype.ext
        exact add_left_cancel (congrArg Subtype.val hbc)⟩
      rw [TauCeti.NovikovSeries.coeff_single_mul_add, one_mul]
      rw [listProd_coeff_eq_finsum_factorLists p degree hdeg e hpos hfin u
        (q.2.toMultiset.sort (· ≤ ·)) h m hm (k - r)]
      apply finsum_congr
      intro l
      by_cases hc : (l.map Prod.fst = q.2.toMultiset.sort (· ≤ ·) ∧
          (l.map fun x => x.2.1).sum = h ∧
          (l.map fun x => x.2.2.1).sum = m ∧
          (l.map fun x => x.2.2.2).sum = k - r ∧
          ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0)
      · have hW : TauCeti.OddSquarefree p m ∧
            l.map Prod.fst = q.2.toMultiset.sort (· ≤ ·) ∧
            q.1 + (l.map fun x => x.2.1).sum = q.1 + h ∧
            (l.map fun x => x.2.2.1).sum = m ∧
            (l.map fun x => x.2.2.2).sum = k - r ∧
            ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0 :=
          ⟨hm, hc.1, by rw [hc.2.1], hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
        rw [ite_eq_left hW, ite_eq_left hc]
      · have hW : ¬ (TauCeti.OddSquarefree p m ∧
            l.map Prod.fst = q.2.toMultiset.sort (· ≤ ·) ∧
            q.1 + (l.map fun x => x.2.1).sum = q.1 + h ∧
            (l.map fun x => x.2.2.1).sum = m ∧
            (l.map fun x => x.2.2.2).sum = k - r ∧
            ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0) := by
          intro hWc
          apply hc
          refine ⟨hWc.2.1, ?_, hWc.2.2.2.1, hWc.2.2.2.2.1, hWc.2.2.2.2.2⟩
          apply Subtype.ext
          exact add_left_cancel (congrArg Subtype.val hWc.2.2.1)
        rw [ite_eq_right hW, ite_eq_right hc]
    · have hz : ((((TauCeti.NovikovSeries.single q.1 1) *
          ((q.2.toMultiset.sort (· ≤ ·)).map u).prod).coeff d).coeff m).coeff (k - r) = 0 := by
        have hcoeff : ((TauCeti.NovikovSeries.single q.1 1) *
            ((q.2.toMultiset.sort (· ≤ ·)).map u).prod).coeff d = 0 := by
          rw [TauCeti.NovikovSeries.coeff_mul_eq_sum
            (s := (∅ : Finset (↥D × ↥D))) (by simp) ?_]
          · simp
          · intro u v huv hu hv
            exfalso
            have hu' : u = q.1 := by
              by_contra hne
              exact hu (TauCeti.NovikovSeries.coeff_single_of_ne hne 1)
            subst hu'
            exact hd ⟨v, huv⟩
        rw [hcoeff]
        simp
      rw [hz]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [ite_eq_right (fun hWc => hd ⟨(l.map fun x => x.2.1).sum, hWc.2.2.1⟩)]
  · have hz : ((((TauCeti.NovikovSeries.single q.1 1) *
        ((q.2.toMultiset.sort (· ≤ ·)).map u).prod).coeff d).coeff m).coeff (k - r) = 0 := by
      rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
      simp
    rw [hz]
    apply finsum_eq_zero_of_forall_eq_zero
    intro l
    rw [ite_eq_right (fun hWc => hm hWc.1)]

end HodgeAtoms
