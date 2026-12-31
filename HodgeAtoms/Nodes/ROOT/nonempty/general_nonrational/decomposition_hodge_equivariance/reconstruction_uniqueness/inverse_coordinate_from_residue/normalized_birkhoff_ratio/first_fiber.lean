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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_generic_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_substituted_coefficient
import TauCeti.Algebra.BigOperators.Finprod
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Contribution with one fixed projected curve class and one fixed label multiset. -/
theorem firstCoefficient_fiber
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
    (desc₀ : Matrix K K (𝒮(p,e,PowerSeries (LaurentSeries ℂ))))
    (h₀ : IsDescendantPowerSeriesEvaluation Y b degree p D e exponent character
      (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a)) desc₀)

    (i j : K) (az : 𝒮(p,e,LaurentSeries ℂ))
    (haz : ∀ d m k, ((az.coeff d).coeff m).coeff k =
      (PowerSeries.coeff 1 (((desc₀ i j).coeff d).coeff m)).coeff k)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hB : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : D) (m : K →₀ ℕ) (k : ℤ) (q : D × (K →₀ ℕ)) :
    let o := Fintype.orderIsoFinOfCardEq K rfl
    let bulk (l : Λ × ℤ) (n : K →₀ ℕ) :=
      if h : l.1 ∈ D then ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a else 0
    let term := ordinaryFourierSolutionRawTerm degree exponent character
      (b.reindex o.symm.toEquiv) (δ ∘ o) B cor bulk
      (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0) (d.val, k) m (-1)
    let S := (Λ × ℤ) × (K →₀ ℕ)
    let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card K) ×
      S × List (Fin (Fintype.card K) × S)
    let key (t : T) : D × (K →₀ ℕ) :=
      (⟨(exponent t.1).1, hexpD t.1⟩, ((t.2.2.2.2.map fun x => o x.1) : Multiset K).toFinsupp)
    (Function.support term).Finite →
      (b.repr (∑ᶠ t : {t // key t = q}, term t.val)) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        (((az.coeff q.1).coeff q.2 *
          (((TauCeti.NovikovSeries.single q.1 1) *
            ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m).coeff k) := by
  intro o bulk term S T key ht
  let U := {t // key t = q}
  let exp₂ (t : U) := (exponent t.val.1).2
  let F (t : U) := term t.val
  let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  let A := (az.coeff q.1).coeff q.2
  let V := (((TauCeti.NovikovSeries.single q.1 1) *
    ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m
  let sign := (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)
  have hF : (Function.support F).Finite :=
    ht.preimage (Subtype.val_injective.injOn (s := _))
  let G (r : ℤ) := ∑ᶠ t : {t // exp₂ t = r}, F t.val
  have hG : Function.HasFiniteSupport G := by
    apply (hF.image exp₂).subset
    intro r hr
    by_contra hn
    apply hr
    exact finsum_eq_zero_of_forall_eq_zero fun t => by
      by_contra hne
      exact hn ⟨t.val, hne, t.property⟩
  have hg (r : ℤ) : coord (G r) = sign * (A.coeff r * V.coeff (k - r)) := by
    obtain ⟨hf, he⟩ := firstFiber_genericCoefficient Y b δ hb degree p hp hδ D e
      exponent character desc₀ h₀ i j az haz B cor hB q r
    have hsub := firstFiber_substitutedCoefficient Y b δ hb degree p hp hδ D e hpos hfin
      exponent hexpD character u hu0 hupar i j B cor hB d m k q r ht hf
    rw [he] at hsub
    exact hsub
  change coord (∑ᶠ t, F t) = sign * (A * V).coeff k
  rw [← TauCeti.finsum_fiberwise exp₂ F hF, map_finsum coord hG]
  let P := Finset.antidiagonal A.isPWO_support V.isPWO_support k
  have hP (x : ℤ × ℤ) (hx : x ∈ P) : x.1 + x.2 = k :=
    (Finset.mem_antidiagonal.mp hx).2.2
  have hs : Function.support (fun r => coord (G r)) ⊆ ↑(P.image Prod.fst) := by
    intro r hr
    rw [Function.mem_support, hg] at hr
    have hn := right_ne_zero_of_mul hr
    exact Finset.mem_image.mpr ⟨(r, k - r), Finset.mem_antidiagonal.mpr
      ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, by simp⟩, rfl⟩
  have hinj : Set.InjOn Prod.fst (↑P : Set (ℤ × ℤ)) := by
    intro a ha b' hb' he
    have ha' := hP a ha
    have hb'' := hP b' hb'
    exact Prod.ext he (by omega)
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hinj, HahnSeries.coeff_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := hP x hx
  rw [hg, show k - x.1 = x.2 by omega]


end HodgeAtoms
