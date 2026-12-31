module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.ramified_loop_point

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coordinates of both translated lifts, with the odd-squarefree test explicit. -/
@[blueprint "HodgeAtoms.slice_translated_loop_coeff"]
theorem slice_translated_loop_coeff
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (s : ℕ) (hs : 0 < s)
    (V W : K → 𝒮(p,e,LaurentSeries ℂ)) (f out g : 𝒮(p,e,LaurentSeries ℂ))
    (h : NovikovSuperSubstitution p e V f out)
    (hW : ∀ i d m k, (((W i).coeff d).coeff m).coeff k =
      if (s : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / s) else 0)
    (hg : ∀ d m k, ((g.coeff d).coeff m).coeff k =
      if (s : ℤ) ∣ k then ((out.coeff d).coeff m).coeff (k / s) else 0)
    (hw : ∀ i, ((W i).coeff 0).coeff 0 = 0)
    (σ : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+*
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hσ : ∀ a, IsLoopBulkSubstitution p e W a (σ a))
    (phase shift : ℂ) :
    let δ (d : D) (m : K →₀ ℕ) (k : ℤ) :=
      (if d = 0 ∧ k = -(s : ℤ) ∧ m = 0 then phase else 0) -
      (if d = 0 ∧ k = 0 ∧ m = 0 then shift else 0)
    ∃ F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)),
      (∀ d m k z, (((F.coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          (if (s : ℤ) ∣ k then ((f.coeff d).coeff m).coeff (k / s) else 0) + δ d m k else 0) ∧
      (∀ d m k z, (((G.coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then ((g.coeff d).coeff m).coeff k + δ d m k else 0) ∧
      σ F = G := by
  intro δ
  let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
  let c : LaurentSeries (LaurentPolynomial ℂ) :=
    HahnSeries.single (-(s : ℤ)) (LaurentPolynomial.C phase) -
    HahnSeries.single 0 (LaurentPolynomial.C shift)
  let C : R := NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id _ _) c)
  obtain ⟨F, G, hF, hG, heq⟩ := ramified_loop_point p e hp hfin s hs V W f out g h hW hg hw σ hσ c
  have hC (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      (((C.coeff d).coeff m).coeff k).coeff z = if z = 0 then δ d m k else 0 := by
    dsimp only [C, δ]
    by_cases hd : d = 0
    · subst d
      rw [NovikovSeries.coeff_single_same]
      by_cases hm : m = 0
      · subst m
        rw [SuperMvPowerSeries.coeff_zero_C]
        dsimp only [c]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single]
        simp only [true_and, and_true]
        refine Eq.trans (congrArg (fun x : LaurentPolynomial ℂ => x.coeff z) ?_)
          (LaurentPolynomial.C_apply _ _)
        rw [map_sub]
        apply congrArg₂ (· - ·)
        · by_cases ha : k = -(s : ℤ) <;> simp only [ha, ite_true, ite_false, map_zero]
        · by_cases hb : k = 0 <;> simp only [hb, ite_true, ite_false, map_zero]
      · rw [SuperMvPowerSeries.coeff_C_of_ne_zero hm, HahnSeries.coeff_zero]
        simp only [hm, and_false, ite_false, sub_zero, ite_self]
        rfl
    · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero]
      simp only [hd, false_and, ite_false, sub_zero, ite_self]
      rfl
  have addC (A : R) (d : D) (m : K →₀ ℕ) (k z : ℤ) (x : ℂ)
      (ha : (((A.coeff d).coeff m).coeff k).coeff z = if z = 0 then x else 0) :
      ((((A + C).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then x + δ d m k else 0 := by
    by_cases hm : OddSquarefree p m
    · rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hC]
      simp only [hm, and_true]
      split <;> simp
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, HahnSeries.coeff_zero,
        ite_eq_right (fun hc => hm hc.2)]
      rfl
  exact ⟨F + C, G + C, fun d m k z => addC F d m k z _ (hF d m k z),
    fun d m k z => addC G d m k z _ (hG d m k z), heq⟩

end HodgeAtoms
