module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The output series of an ordinary Fourier solution is determined by the target, the
parameter and the input: the pairing and the correlators are unique, and the output is the sum
of the terms they give. -/
theorem ordinaryFourierSolutionValue_out_unique (Y : SmoothProjectiveComplexVariety)
    {L J K : Type} [AddCommMonoid L] [LinearOrder J] [Fintype K] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hδ : ∀ a, ∃ c, b a = DirectSum.of _ (δ a) c)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {out out' : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out') :
    out = out' := by
  rw [ordinaryFourierSolutionValue_def_rawTerm] at h h'
  obtain ⟨B, cor, hin, hval⟩ := h
  obtain ⟨B', cor', hin', hval'⟩ := h'
  obtain ⟨hB, hcor⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  subst hB
  subst hcor
  have hb : ∀ a, ∃ c, (b.reindex (Fintype.equivFin K)) a =
      DirectSum.of _ (δ ((Fintype.equivFin K).symm a)) c := fun a => by
    rw [Module.Basis.reindex_apply]
    exact hδ _
  funext l m z
  exact (hval _ (b.reindex (Fintype.equivFin K)) _ hb l m z).2.trans
    (hval' _ (b.reindex (Fintype.equivFin K)) _ hb l m z).2.symm

/-- The coefficient family of the descendant fundamental solution is determined by the target,
the basis and the parameter. -/
theorem isDescendantCoefficientFamily_unique
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → 𝒮(p,energy,LaurentSeries ℂ))
    {c c' : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ}
    (h : IsDescendantCoefficientFamily Y b degree p D energy exponent character u c)
    (h' : IsDescendantCoefficientFamily Y b degree p D energy exponent character u c')
    (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
    c i j d m k z = c' i j d m k z := by
  obtain ⟨δ, hδ, hM⟩ := (isDescendantCoefficientFamily_iff Y b degree p D energy exponent
    character u c).mp h
  obtain ⟨δ', hδ', hM'⟩ := (isDescendantCoefficientFamily_iff Y b degree p D energy exponent
    character u c').mp h'
  have hdeg : δ' = δ := by
    funext a
    obtain ⟨x, hx⟩ := hδ a
    obtain ⟨y, hy⟩ := hδ' a
    by_contra hne
    refine b.ne_zero a ?_
    have hy0 : y = 0 := by
      have hc := congrArg (fun v => v (δ' a)) (hx.symm.trans hy)
      dsimp only at hc
      rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at hc
      exact hc.symm
    rw [hy, hy0, map_zero]
  subst hdeg
  have hout := ordinaryFourierSolutionValue_out_unique Y degree exponent character b δ' hδ
    _ _ (hM j) (hM' j)
  have hsum := congrFun (congrFun (congrFun hout (d.1, k)) m) z
  simp only [Subtype.coe_eta] at hsum
  have hrepr := congrFun (congrArg (fun x => ⇑(b.repr x)) hsum) i
  have hsign : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ' i)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine mul_left_cancel₀ hsign ?_
  simpa [Finsupp.single_apply] using hrepr

/-- The matrix of a descendant evaluation is determined by the target, the basis and the
parameter. -/
theorem isDescendantMatrixEvaluation_unique
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → 𝒮(p,energy,LaurentSeries ℂ))
    {M M' : Matrix J J (𝒮(p,energy,LaurentSeries (LaurentPolynomial ℂ)))}
    (h : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M)
    (h' : IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M') :
    M = M' := by
  have key := isDescendantCoefficientFamily_unique Y b degree p D energy exponent character u
    ((isDescendantMatrixEvaluation_iff Y b degree p D energy exponent character u M).mp h)
    ((isDescendantMatrixEvaluation_iff Y b degree p D energy exponent character u M').mp h')
  refine Matrix.ext fun i j => TauCeti.NovikovSeries.ext fun d => ?_
  refine TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
  exact HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => key i j d m k z)

end HodgeAtoms
