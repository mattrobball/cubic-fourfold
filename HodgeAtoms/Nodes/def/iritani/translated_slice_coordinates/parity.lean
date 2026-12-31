module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api

public section

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A monomial of integral degree `2 - c` in an even curve degree, an even power of the loop
variable and coordinates of degrees `2 - w a` has the parity of `c`, when the parity of the
coordinate `a` is that of `w a`. -/
theorem oddDegree_eq_of_weight {K : Type} (p : K → ZMod 2) (w : K → ℤ)
    (hw : ∀ a, ((w a : ℤ) : ZMod 2) = p a) (n : K →₀ ℕ) (g k c : ℤ) (hg : Even g)
    (h : g - 2 * k + n.sum (fun a j => (j : ℤ) * (2 - w a)) = 2 - c) :
    (TauCeti.oddDegree p n : ZMod 2) = (c : ZMod 2) := by
  obtain ⟨m, rfl⟩ := hg
  have h7 : (2 : ZMod 2) = 0 := by decide
  have h5 : ((n.sum fun a j => (j : ℤ) * (2 - w a) : ℤ) : ZMod 2) =
      (TauCeti.oddDegree p n : ZMod 2) := by
    rw [TauCeti.oddDegree_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_mul, Int.cast_sub, hw, Int.cast_natCast, Int.cast_ofNat, h7, zero_sub]
    have h6 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h8 : (-1 : ZMod 2) = 1 := by decide
    rcases h6 (p a) with h | h <;> simp [h, h8]
  have h9 : ∀ x : ZMod 2, -x = x := by decide
  have h4 := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [Int.cast_add, h5, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, h7,
    zero_mul, sub_zero, ← two_mul, h7, zero_mul, zero_add, zero_sub, h9] at h4
  exact h4

/-- The members of a translated slice coordinate family are even: if the target series are
homogeneous and substitution of an inverse of the slice map preserves homogeneity, then a
monomial occurs in the `i`-th translated coordinate only if it has the parity of the `i`-th
class. -/
theorem translatedSliceCoordinate_parity
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    (p : K → ZMod 2) (e : D →+ ℝ) (eW : W →+ ℝ) (curve : D → W) (stride : ℕ)
    (T target : K → 𝒮(p,eW,LaurentSeries R)) (coords f : K → 𝒮(p,e,LaurentSeries R))
    (hfam : IsTranslatedSliceCoordinateFamily p e eW curve stride T target coords f)
    (g : W → ℤ) (hg : ∀ d, Even (g d)) (w c : K → ℤ)
    (hw : ∀ a, ((w a : ℤ) : ZMod 2) = p a) (hc : ∀ a, ((c a : ℤ) : ZMod 2) = p a)
    (hinv : ∀ V : K → 𝒮(p,eW,LaurentSeries R), IsAdmissibleCoordinateInverse p eW T V →
      ∀ (δ : ℤ) (a b : 𝒮(p,eW,LaurentSeries R)),
        (∀ (d : W) (n : K →₀ ℕ) (k : ℤ),
          g d - 2 * k + n.sum (fun a j => (j : ℤ) * (2 - w a)) ≠ δ →
            ((a.coeff d).coeff n).coeff k = 0) →
        NovikovSuperSubstitution p eW V a b →
        ∀ (d : W) (n : K →₀ ℕ) (k : ℤ),
          g d - 2 * k + n.sum (fun a j => (j : ℤ) * (2 - w a)) ≠ δ →
            ((b.coeff d).coeff n).coeff k = 0)
    (htarget : ∀ (i : K) (d : W) (n : K →₀ ℕ) (k : ℤ),
      g d - 2 * k + n.sum (fun a j => (j : ℤ) * (2 - w a)) ≠ 2 - c i →
        (((target i).coeff d).coeff n).coeff k = 0) :
    ∀ i d m, ((f i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i := by
  classical
  intro i d m hne
  obtain ⟨V, U, hV, hU, hco, hf⟩ :=
    (isTranslatedSliceCoordinateFamily_iff p e eW curve stride T target coords f).mp hfam
  have h0 : ((coords i).coeff d).coeff m ≠ 0 := by
    intro hz
    apply hne
    rw [hf i, TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub, hz, zero_sub,
      neg_eq_zero]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same]
      by_cases hm : m = 0
      · subst hm
        rw [TauCeti.SuperMvPowerSeries.coeff_zero_C]
        exact hz
      · exact TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hm _
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      rfl
  obtain ⟨k, hk⟩ : ∃ k, (((coords i).coeff d).coeff m).coeff k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (HahnSeries.ext (funext hcon))
  rw [hco i d m k] at hk
  split_ifs at hk
  · have h1 := not_imp_comm.mp
      (hinv V hV (2 - c i) (target i) (U i) (htarget i) (hU i) (curve d) m (k / stride)) hk
    rw [← hc i]
    exact oddDegree_eq_of_weight p w hw m (g (curve d)) (k / stride) (c i) (hg _) h1
  · exact absurd rfl hk

end HodgeAtoms
