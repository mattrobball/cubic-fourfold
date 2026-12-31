module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs

import HodgeAtoms.Nodes.def.iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.def.iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.def.iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The coefficient of `z⁻¹` in the ordinary descendant fundamental solution at the point
whose coordinates are the bulk variables commutes with substituting the bulk series `u`: if
`az` and `bz` are super series over the Laurent series whose coefficients are the `PowerSeries`
coefficients of `1` of the respective matrix entries of the two descendant evaluations (at the
generic bulk variables and at `u`), then `bz` is the ordered signed Novikov substitution of
`az` by `u`. -/
theorem novikovSuperSubstitution_firstCoefficient
    {K Λ : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : K → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (hδ : ∀ k, (δ k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : K → 𝒮(p,e,LaurentSeries ℂ))
    (hu0 : ∀ a, ((u a).coeff 0).coeff 0 = 0)
    (hupar : ∀ a d m, ((u a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (desc₀ desc : Matrix K K (𝒮(p,e,PowerSeries (LaurentSeries ℂ))))
    (h₀ : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character
      (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)) desc₀)
    (h : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character u desc)
    (i j : K) (az bz : 𝒮(p,e,LaurentSeries ℂ))
    (haz : ∀ d m k, ((az.coeff d).coeff m).coeff k =
      (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k)
    (hbz : ∀ d m k, ((bz.coeff d).coeff m).coeff k =
      (PowerSeries.coeff 1 (((desc i j).coeff d).coeff m)).coeff k) :
    NovikovSuperSubstitution p e u az bz := by
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff] at h
  obtain ⟨δ', hb', heval⟩ := h
  have he : δ = δ' := by
    funext a
    by_contra hn
    obtain ⟨x, hx⟩ := hb' a
    have hzero := gradedBasis_repr_of_ne b δ hb (δ' a) x a hn
    rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  subst δ'
  obtain ⟨B, cor, hB, ht⟩ := (ordinaryFourierSolutionValue_def_rawTerm ..).mp (heval j)
  let o := Fintype.orderIsoFinOfCardEq K rfl
  have hbo : ∀ a, ∃ x, (b.reindex o.symm.toEquiv) a = DirectSum.of _ ((δ ∘ o) a) x := by
    intro a
    rw [Module.Basis.reindex_apply]
    exact hb (o a)
  rw [NovikovSuperSubstitution_def]
  intro d m
  let prod (q : D × (K →₀ ℕ)) := (az.coeff q.1).coeff q.2 *
    (((TauCeti.NovikovSeries.single q.1 1) *
      ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m
  have hf : (Function.support prod).Finite :=
    (novikovSuper_monomials_finite hpos hfin u hu0 d m).subset fun q hq hz =>
      hq (by unfold prod; rw [hz, mul_zero])
  refine ⟨hf, ?_⟩
  apply HahnSeries.ext
  funext k
  obtain ⟨hfinT, hval⟩ := ht _ (b.reindex o.symm.toEquiv) (δ ∘ o) hbo (d.val, k) m (-1)
  let S := (Λ × ℤ) × (K →₀ ℕ)
  let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card K) ×
    S × List (Fin (Fintype.card K) × S)
  let key (t : T) : D × (K →₀ ℕ) :=
    (⟨(exponent t.1).1, hexpD t.1⟩, ((t.2.2.2.2.map fun x => o x.1) : Multiset K).toFinsupp)
  let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  let get : LaurentSeries ℂ →+ ℂ :=
    { toFun := fun a => a.coeff k
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let sign := (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)
  have gather (term : T → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (htf : (Function.support term).Finite)
      (hfib : ∀ q, coord (∑ᶠ t : {t // key t = q}, term t.val) = sign * get (prod q)) :
      coord (∑ᶠ t, term t) = sign * get (∑ᶠ q, prod q) := by
    have hs : Function.HasFiniteSupport
        (fun q => ∑ᶠ t : {t // key t = q}, term t.val) := by
      apply (htf.image key).subset
      intro q hq
      by_contra hn
      apply hq
      exact finsum_eq_zero_of_forall_eq_zero fun t => by
        by_contra hne
        exact hn ⟨t.val, hne, t.property⟩
    rw [← TauCeti.finsum_fiberwise key _ htf, map_finsum coord hs]
    let g : LaurentSeries ℂ →+ ℂ := (LinearMap.mul ℂ ℂ sign).toAddMonoidHom.comp get
    change _ = g (∑ᶠ q, prod q)
    rw [map_finsum g hf]
    exact finsum_congr hfib
  have hg := gather _ hfinT fun q =>
    firstCoefficient_fiber Y b δ hb degree p hp hδ D e hpos hfin exponent hexpD
      character u hu0 hupar desc₀ h₀ i j az haz B cor hB d m k q hfinT
  rw [← hval, dite_eq_left d.property] at hg
  change ((bz.coeff d).coeff m).coeff k = get (∑ᶠ q, prod q)
  apply mul_left_cancel₀ (show sign ≠ 0 by unfold sign; exact pow_ne_zero _ (by norm_num))
  rw [hbz, ← hg, map_sum, Finset.sum_eq_single i]
  · rw [map_smul]
    have hi : coord (b i) = 1 := by
      change b.repr (b i) i = 1
      simp
    rw [hi, smul_eq_mul, mul_one, ite_eq_left (by decide : (-1 : ℤ) ≤ 0)]
    rfl
  · intro a _ ha
    rw [map_smul]
    have hi : coord (b a) = 0 := by
      change b.repr (b a) i = 0
      simp [Ne.symm ha]
    rw [hi, smul_zero]
  · simp

end HodgeAtoms
