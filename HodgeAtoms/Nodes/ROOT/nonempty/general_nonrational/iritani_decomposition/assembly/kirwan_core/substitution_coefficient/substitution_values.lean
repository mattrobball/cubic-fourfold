module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.HahnSeries.Map
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map

/-!
The substitution of loop series as a ring homomorphism, with its values on constants, curve monomials
and variables.
-/

public noncomputable section

open scoped BigOperators
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The admissible substitution of `u` on loop series is a ring homomorphism. It fixes the constants and
the curve monomials, sends the variable `i` to `u i`, and each coefficient of its value depends on
finitely many coefficients of the argument. -/
theorem loopBulkSubstitution_ringHom_values
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hpos : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i) :
    ∃ θ : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+*
        𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
      (∀ a, IsLoopBulkSubstitution p e u a (θ a)) ∧
      (∀ c, θ (NovikovSeries.single 0 (SuperMvPowerSeries.C p _ c)) =
        NovikovSeries.single 0 (SuperMvPowerSeries.C p _ c)) ∧
      (∀ d, θ (NovikovSeries.single d 1) = NovikovSeries.single d 1) ∧
      (∀ i d m, ((θ (NovikovSeries.single 0 (SuperMvPowerSeries.X p _ i))).coeff d).coeff m =
        HahnSeries.mapRingHom LaurentPolynomial.C (((u i).coeff d).coeff m)) ∧
      ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)),
        ∀ f f' : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
          (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((θ f).coeff d).coeff n = ((θ f').coeff d).coeff n := by
  classical
  let L := LaurentSeries ℂ
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let ι : L →+* A := HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  obtain ⟨φ, hc, hsingle⟩ := novikovSuper_coeff_map p e ι
  let V := fun i => φ (u i)
  have hV : ∀ i, ((V i).coeff 0).coeff 0 = 0 := fun i =>
    (hc (u i) 0 0).trans (by rw [hu, map_zero])
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hpar
  have hs' : ∀ i j, V i * V j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (V j * V i) := by
    intro i j
    have h := congrArg φ (hs i j)
    split_ifs at h ⊢ <;> simpa only [V, Units.neg_smul, one_smul, map_neg, map_mul] using h
  have hq' : ∀ i, p i = 1 → V i * V i = 0 := by
    intro i hi
    simp only [V, ← map_mul, hq i hi, map_zero]
  obtain ⟨σ, hσ, hσlin, hσmon, hσfin⟩ := novikovSuperSubstitution_ringHom hpos hfin V hV hs' hq'
  refine ⟨σ, ?_, ?_, ?_, ?_, hσfin⟩
  · intro a
    refine (loopBulkSubstitution_iff_rowSum p e hpos hfin u hu a (σ a)).mpr ?_
    intro d m
    have hw (t : D × (K →₀ ℕ)) :
        ((NovikovSeries.single t.1 1 *
          (List.map (fun i => V i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m =
        ι (((NovikovSeries.single t.1 1 *
          (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) := by
      rw [← hc, map_mul, hsingle, map_list_prod, List.map_map]
      simp only [Function.comp_def, map_pow, V]
    rw [novikovSuperSubstitution_coeff_eq_sum (hσ a) d m
      (novikovSuper_monomials_finite hpos hfin u hu d m).toFinset (by
        intro t ht
        apply (Set.Finite.mem_toFinset _).mpr
        intro h
        exact ht ((hw t).trans ((congrArg ι h).trans (map_zero ι))))]
    exact Finset.sum_congr rfl fun t _ => by rw [hw, mul_comm]
  · intro c
    have h := (novikovSuper_smul_eq_mul (par := p) (energy := e) c
      (1 : 𝒮(p,e,A))).1
    rw [mul_one] at h
    rw [← h, hσlin c 1, map_one]
  · intro d
    have hm := hσmon (d, (0 : K →₀ ℕ))
    change σ (NovikovSeries.single d
        (SuperMvPowerSeries.monomial p (AlgHom.id A A) (0 : K →₀ ℕ) 1)) =
      NovikovSeries.single d 1 *
        (List.map (fun i => V i ^ (0 : K →₀ ℕ) i) ((0 : K →₀ ℕ).support.sort)).prod at hm
    have hmon0 : (List.map (fun i => V i ^ (0 : K →₀ ℕ) i)
        ((0 : K →₀ ℕ).support.sort)).prod = 1 := by
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil]
    rw [← SuperMvPowerSeries.one_def] at hm
    rw [hm, hmon0, mul_one]
  · intro i d m
    have hm := hσmon (0, Finsupp.single i 1)
    dsimp only at hm
    have hmon : (List.map (fun j => V j ^ (Finsupp.single i 1) j)
        ((Finsupp.single i 1).support.sort)).prod = V i := by
      rw [Finsupp.support_single i one_ne_zero, Finset.sort_singleton, List.map_singleton,
        List.prod_singleton, Finsupp.single_eq_same, pow_one]
    rw [SuperMvPowerSeries.X_def, hm, hmon, NovikovSeries.single_zero_one, one_mul]
    exact hc (u i) d m

end HodgeAtoms
