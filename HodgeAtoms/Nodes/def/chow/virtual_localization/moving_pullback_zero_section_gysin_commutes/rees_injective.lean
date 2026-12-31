module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin

public section

open LaurentPolynomial

namespace HodgeAtoms

universe u v

/-- The global Rees-tower map is injective. -/
theorem reesTowerGlobal_injective {R : Type u} [CommRing R] (I : Ideal R)
    (ι : Type v) [Fintype ι] : Function.Injective (reesTowerGlobal I ι) := by
  let D := MvPolynomial ι (LaurentPolynomial R)
  let tUnit : (LaurentPolynomial R)ˣ :=
    { val := LaurentPolynomial.T (1 : ℤ)
      inv := LaurentPolynomial.T (-1 : ℤ)
      val_inv := by
        rw [← LaurentPolynomial.T_add,
          show (1 : ℤ) + (-1) = 0 by norm_num, LaurentPolynomial.T_zero]
      inv_val := by
        rw [← LaurentPolynomial.T_add,
          show (-1 : ℤ) + 1 = 0 by norm_num, LaurentPolynomial.T_zero] }
  let u : Dˣ := Units.map (MvPolynomial.C : LaurentPolynomial R →+* D) tUnit
  have hu_val : ((u : Dˣ) : D) =
      MvPolynomial.C (LaurentPolynomial.T (1 : ℤ)) := rfl
  have hu_inv : ((u⁻¹ : Dˣ) : D) =
      MvPolynomial.C (LaurentPolynomial.T (-1 : ℤ)) := rfl
  have hu_pow_nat : ∀ k : ℕ,
      ((u ^ k : Dˣ) : D) = MvPolynomial.C (LaurentPolynomial.T (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, Units.val_one]
        change (1 : D) = MvPolynomial.C (LaurentPolynomial.T (0 : ℤ))
        rw [LaurentPolynomial.T_zero, map_one]
    | succ k ih =>
        rw [pow_succ, Units.val_mul, ih, hu_val, ← map_mul,
          ← LaurentPolynomial.T_add]
        congr 2
  have hu_inv_pow_nat : ∀ k : ℕ,
      ((u⁻¹ ^ k : Dˣ) : D) =
        MvPolynomial.C (LaurentPolynomial.T (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, Units.val_one]
        change (1 : D) =
          MvPolynomial.C (LaurentPolynomial.T (-((0 : ℕ) : ℤ)))
        rw [show -((0 : ℕ) : ℤ) = (0 : ℤ) by norm_num,
          LaurentPolynomial.T_zero, map_one]
    | succ k ih =>
        rw [pow_succ, Units.val_mul, ih, hu_inv, ← map_mul,
          ← LaurentPolynomial.T_add]
        congr 2
        push_cast
        ring
  have hu_pow : ∀ n : ℤ,
      ((u ^ n : Dˣ) : D) = MvPolynomial.C (LaurentPolynomial.T n) := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn
      rw [hk, zpow_natCast]
      exact hu_pow_nat k
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
      have hneg : u ^ (-(k : ℤ)) = u⁻¹ ^ k := by
        rw [zpow_neg, zpow_natCast]
        exact (inv_pow u k).symm
      rw [hneg]
      exact hu_inv_pow_nat k
  let f : MvPolynomial ι R →+* D :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp LaurentPolynomial.C)
      (fun i => (MvPolynomial.X i : D) * ((u⁻¹ : Dˣ) : D))
  let g : LaurentPolynomial (MvPolynomial ι R) →+* D :=
    LaurentPolynomial.eval₂ f u
  have hC : ∀ p : LaurentPolynomial R,
      g (reesTowerLaurentHom ι p) = MvPolynomial.C p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add, map_add, hp, hq, map_add]
    | C_mul_T n a =>
        dsimp only [g]
        rw [reesTowerLaurentHom_C_mul_T ι a n,
          LaurentPolynomial.eval₂_C_mul_T, hu_pow n]
        have hfC : f (MvPolynomial.C a) =
            MvPolynomial.C (LaurentPolynomial.C a) := by
          dsimp only [f]
          exact MvPolynomial.eval₂Hom_C _ _ a
        rw [hfC, ← map_mul]
  have hg : g.comp (reesTowerGlobal I ι) =
      MvPolynomial.map (I.extendedReesAlgebra.val.toRingHom :
        I.extendedReesAlgebra →+* LaurentPolynomial R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      rw [RingHom.comp_apply, reesTowerGlobal_C, MvPolynomial.map_C]
      exact hC (r : LaurentPolynomial R)
    · intro i
      rw [RingHom.comp_apply, reesTowerGlobal_X, MvPolynomial.map_X]
      dsimp only [g]
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
        hu_pow 1]
      have hfX : f (MvPolynomial.X i) =
          (MvPolynomial.X i : D) * ((u⁻¹ : Dˣ) : D) := by
        dsimp only [f]
        exact MvPolynomial.eval₂Hom_X' _ _ i
      rw [hfX, ← hu_val, mul_assoc, Units.inv_mul, mul_one]
  have hval : Function.Injective
      (I.extendedReesAlgebra.val.toRingHom :
        I.extendedReesAlgebra →+* LaurentPolynomial R) :=
    fun x y h => Subtype.ext h
  have hinj : Function.Injective (g.comp (reesTowerGlobal I ι)) := by
    rw [hg]
    exact MvPolynomial.map_injective (I.extendedReesAlgebra.val.toRingHom) hval
  intro x y hxy
  apply hinj
  rw [RingHom.comp_apply, RingHom.comp_apply, hxy]

end HodgeAtoms
