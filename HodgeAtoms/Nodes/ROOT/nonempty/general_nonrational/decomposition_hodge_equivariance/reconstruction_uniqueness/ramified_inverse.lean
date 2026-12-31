module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.slice_ramification
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Ramification preserves the identity linear term and the parity required for inversion. -/
theorem exists_ramifiedSliceInverse
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Finite K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (stride : ℕ) (hs : 0 < stride)
    (T : K → 𝒮(p,e,LaurentSeries ℂ))
    (h0 : ∀ i, ((T i).coeff 0).coeff 0 = 0)
    (h1 : ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0)
    (g : D → ℤ) (hg : ∀ d, Even (g d)) (w : K → ℤ) (hw : ∀ i, (w i : ZMod 2) = p i)
    (hwt : ∀ i d (m : K →₀ ℕ) (k : ℤ), g d - 2 * k + m.sum (fun j a => (a : ℤ) * (2 - w j)) ≠ 2 - w i →
      (((T i).coeff d).coeff m).coeff k = 0) :
    ∃ Tθ Vθ : K → 𝒮(p,e,LaurentSeries ℂ),
      (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((T i).coeff d).coeff m).coeff (k / stride) else 0) ∧
      IsAdmissibleCoordinateInverse p e Tθ Vθ ∧
      ∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i := by
  choose U hU using fun i => novikovSuper_ramify_curve p e e hfin id stride hs (T i)
  have hu0 (i : K) : ((U i).coeff 0).coeff 0 = 0 := by
    refine HahnSeries.ext (funext fun k => ?_)
    simp only [hU, id_eq, h0, HahnSeries.coeff_zero, ite_self]
  have hu1 (i j : K) : ((U i).coeff 0).coeff (Finsupp.single j 1) =
      if i = j then 1 else 0 := by
    refine HahnSeries.ext (funext fun k => ?_)
    rw [hU, id_eq, h1]
    by_cases hij : i = j
    · rw [if_pos hij, HahnSeries.coeff_one, HahnSeries.coeff_one]
      by_cases hk : k = 0
      · simp [hk]
      rw [if_neg hk]
      split_ifs with hd hd0
      · exact False.elim (hk ((Int.mul_ediv_cancel_of_dvd hd).symm.trans (by rw [hd0, mul_zero])))
      all_goals rfl
    · simp only [if_neg hij, HahnSeries.coeff_zero, ite_self]
  have hup : ∀ i d m, ((U i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i := by
    intro i d m hn
    by_contra hbad
    apply hn
    refine HahnSeries.ext (funext fun k => ?_)
    rw [hU, id_eq, HahnSeries.coeff_zero]
    split
    · apply hwt
      exact fun he => hbad ((oddDegree_eq_of_weight p w hw m (g d) _ (w i) (hg d) he).trans (hw i))
    · rfl
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨V, hv0, hvp, hVU, hUV⟩ := novikovSuper_exists_inverse hp hfin h2 hu0 hu1 hup
  exact ⟨U, V, hU, (isAdmissibleCoordinateInverse_iff p e U V).mpr
    (fun i => ⟨hv0 i, hVU i, hUV i⟩), hvp⟩

end HodgeAtoms
