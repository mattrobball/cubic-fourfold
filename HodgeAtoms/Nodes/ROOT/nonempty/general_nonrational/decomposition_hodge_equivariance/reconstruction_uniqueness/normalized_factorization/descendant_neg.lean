module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A matrix satisfying the descendant matrix evaluation has no positive loop coefficients in its
entries. -/
theorem descendantMatrix_neg
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → 𝒮(p,energy,LaurentSeries ℂ))
    (M : Matrix J J (𝒮(p,energy,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M) :
    ∀ i j d m k (z : ℤ), 0 < z →
      ((((M i j).coeff d).coeff m).coeff k).coeff z = 0 := by
  classical
  intro i j d m k z hz
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  have houtall :
      ∃ δ : J → ℕ, (∀ a, ∃ x, b a = DirectSum.of _ (δ a) x) ∧
        ∀ j, OrdinaryFourierSolutionValue Y degree exponent character
          (fun l m => if h : l.1 ∈ D then
            ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
          (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
          (fun l m z => if h : l.1 ∈ D then
            ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0) :=
    (isDescendantCoefficientFamily_iff Y b degree p D energy exponent character u
      (fun i j d m k z => ((((M i j).coeff d).coeff m).coeff k).coeff z)).mp
      ((isDescendantMatrixEvaluation_iff Y b degree p D energy exponent character u M).mp hM)
  obtain ⟨δ, hδ, hout⟩ := houtall
  let lin : (Λ × ℤ) → (K →₀ ℕ) → ℤ → H :=
    fun l m z => if h : l.1 ∈ D then
      ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0
  have houtj : OrdinaryFourierSolutionValue Y degree exponent character
      (fun l m => if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) lin := by
    simpa [lin] using hout j
  obtain ⟨B, cor, hIn, hval⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y degree exponent character
      (fun l m => if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) lin).mp houtj
  obtain ⟨N0, b0, deg0, hb0⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
  let l : Λ × ℤ := (d.val, k)
  have houtzero : lin l m z = 0 := by
    have hrawfin := (hval N0 b0 deg0 hb0 l m z)
    have hraw := hrawfin.2
    have hsumzero :
        (∑ᶠ t, ordinaryFourierSolutionRawTerm degree exponent character b0 deg0 B cor
          (fun l m => if h : l.1 ∈ D then
            ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
          (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0)
          l m z t) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      rcases t with ⟨d0, k0, a, vIndex, factors⟩
      by_cases hk0 : k0 = 0
      · rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [ite_eq_left (Or.inr (Or.inr (Or.inl (by rw [hk0]; exact_mod_cast hz))))]
      · have hv_coeff :
            ((if vIndex.1 = 0 ∧ vIndex.2 = 0 then Polynomial.C (b j) else (0 : Polynomial H)).coeff k0)
              = 0 := by
          by_cases hpos : vIndex.1 = 0 ∧ vIndex.2 = 0
          · rw [ite_eq_left hpos, Polynomial.coeff_C, ite_eq_right hk0]
          · rw [ite_eq_right hpos, Polynomial.coeff_zero]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        simp [hv_coeff]
    rw [hraw, hsumzero]
  have hlineq : lin l m z = 0 := houtzero
  have hsum : (∑ a : J, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ a) *
      ((((M a j).coeff d).coeff m).coeff k).coeff z) • b a) = 0 := by
    dsimp only [lin] at hlineq
    have hdmem : l.1 ∈ D := d.property
    rw [dite_eq_left hdmem] at hlineq
    have hsub : (⟨l.1, hdmem⟩ : D) = d := Subtype.ext rfl
    have hl2 : l.2 = k := rfl
    simpa [l, hsub, hl2] using hlineq
  have hrepr_sum : ∀ (w : J → ℂ), b.repr (∑ a : J, w a • b a) i = w i := by
    intro w
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · simp [map_smul, Module.Basis.repr_self]
    · intro a _ hai
      simp [map_smul, Module.Basis.repr_self, hai]
    · intro hi
      simp at hi
  have hrepr := hrepr_sum
    (fun a => ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ a) *
      ((((M a j).coeff d).coeff m).coeff k).coeff z))
  rw [hsum, map_zero] at hrepr
  have hsign : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hrepr.symm).resolve_left hsign

end HodgeAtoms
