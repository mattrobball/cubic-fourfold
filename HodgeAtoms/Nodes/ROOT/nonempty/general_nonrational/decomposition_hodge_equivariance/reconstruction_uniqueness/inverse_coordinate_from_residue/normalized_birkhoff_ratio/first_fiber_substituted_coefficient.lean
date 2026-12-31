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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_shifted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_raw_lists
import TauCeti.Algebra.BigOperators.Finprod
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Fix the full curve exponent, including the Laurent exponent r, and label multiplicities in a raw first descendant sum with constant input. Given finite raw and curve supports, its coordinate equals the sorted fundamental solution curve sum times the shifted ordered monomial coefficient at Laurent power k minus r and the two output parity signs. -/
theorem firstFiber_substitutedCoefficient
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
    (i j : K)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hB : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : D) (m : K →₀ ℕ) (k : ℤ) (q : D × (K →₀ ℕ)) (r : ℤ) :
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
    let b' := b.reindex o.symm.toEquiv
    let odd (a : Fin (Fintype.card K)) := decide (δ (o a) % 2 = 1)
    let powers := ((q.2.toMultiset.sort.map o.symm : Multiset (Fin (Fintype.card K))).toFinsupp)
    let C (β : effectiveNumericalCurveClasses Y.structureMap) : ℂ :=
      if exponent β = (q.1.val, r) then
        character β * b.repr (genusZeroFundamentalSolution B b' odd cor
          (b j) (odd (o.symm j)) β powers 1) i
      else 0
    let exp₂ (t : {t // key t = q}) := (exponent t.val.1).2
    (Function.support term).Finite → (Function.support C).Finite →
      (b.repr (∑ᶠ t : {t // exp₂ t = r}, term t.val.val)) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * (∑ᶠ β, C β) *
          ((((TauCeti.NovikovSeries.single q.1 1) *
            ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m).coeff (k - r)) := by
  intro o bulk term S T key b' odd powers C exp₂ ht hc
  let U := {t // exp₂ t = r}
  let curve (t : U) := t.val.val.1
  let F (t : U) := term t.val.val
  let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  let V := ((((TauCeti.NovikovSeries.single q.1 1) *
    ((q.2.support.sort.map fun a => u a ^ q.2 a).prod)).coeff d).coeff m).coeff (k - r)
  let g : ℂ →+ ℂ :=
    { toFun := fun c => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * c * V)
      map_zero' := by simp
      map_add' := by intro a b₀; simp only [mul_add, add_mul] }
  have hinj : Function.Injective (fun t : U => t.val.val) := by
    intro t t' he
    exact Subtype.ext (Subtype.ext he)
  have hF : (Function.support F).Finite := ht.preimage hinj.injOn
  let G (β : effectiveNumericalCurveClasses Y.structureMap) :=
    ∑ᶠ t : {t // curve t = β}, F t.val
  have hG : Function.HasFiniteSupport G := by
    apply (hF.image curve).subset
    intro β hβ
    by_contra hn
    apply hβ
    exact finsum_eq_zero_of_forall_eq_zero fun t => by
      by_contra hne
      exact hn ⟨t.val, hne, t.property⟩
  change coord (∑ᶠ t, F t) = g (∑ᶠ β, C β)
  rw [← TauCeti.finsum_fiberwise curve F hF, map_finsum coord hG, map_finsum g hc]
  apply finsum_congr
  intro β
  have hs := firstFiber_shiftedProduct degree p hp D e hpos hfin u d m k q r
  have hr := firstFiber_rawLists Y b δ hb degree p hp hδ D e exponent hexpD character u
    hu0 hupar i j B cor hB d m k q r β ht
  dsimp only at hs
  rw [hs] at hr
  exact hr


end HodgeAtoms
