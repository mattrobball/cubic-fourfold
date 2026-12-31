module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- If the Laurent coefficients of a homogeneous element vanish in all `Z`-exponents up to `j`,
then so do those of its product with any homogeneous element. -/
@[blueprint "cone_laurent_product_test.homogeneous_vanishing"]
theorem coneLaurentProductTest_homogeneousVanishing
    (R : Type) [CommRing R]
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (j : ℕ) (u v : ℤ) (x : GS u) (y : GS v)
    (hx : ∀ i ≤ j, ∀ k : ℤ, laur.1.2.2 i k (x : S) = 0) :
    ∀ i ≤ j, ∀ k : ℤ, laur.1.2.2 i k ((x : S) * (y : S)) = 0 := by
  classical
  intro i hi k
  let X := (laur.degreeEquiv u).symm x
  let Y := (laur.degreeEquiv v).symm y
  have hxX : (laur.degreeEquiv u X : S) = (x : S) := by
    simp only [X, LinearEquiv.apply_symm_apply]
  have hyY : (laur.degreeEquiv v Y : S) = (y : S) := by
    simp only [Y, LinearEquiv.apply_symm_apply]
  by_cases hw : u + v = (i : ℤ) * degZ + k * degA
  · -- The product lies in the degree read by coefficient `(i, k)`.
    have lower_of (f : LaurentPolynomial (Polynomial R)) :
        ∃ m : ℕ, ∀ t : ℤ, t < -(m : ℤ) → f.coeff t = 0 := by
      let s : Finset ℕ := f.coeff.support.image Int.natAbs
      refine ⟨s.sum (fun n => n), ?_⟩
      intro t ht
      by_contra hne
      have htmem : t ∈ f.coeff.support := (Finsupp.mem_support_iff).mpr hne
      have him : t.natAbs ∈ s := Finset.mem_image.mpr ⟨t, htmem, rfl⟩
      have hle : t.natAbs ≤ s.sum (fun n => n) :=
        Finset.single_le_sum (f := fun n => n) (fun _ _ => Nat.zero_le _) him
      have hleZ : (t.natAbs : ℤ) ≤ ∑ n ∈ s, (n : ℤ) := by
        rw [← Nat.cast_sum]
        exact (Int.ofNat_le).mpr hle
      omega
    obtain ⟨a0, ha0⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ 0
      ((TauCeti.ModuleTower.quotients _ _).limπ 0 X)
    obtain ⟨b0, hb0⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _ 0
      ((TauCeti.ModuleTower.quotients _ _).limπ 0 Y)
    obtain ⟨mX, hmX0⟩ := lower_of a0.1
    obtain ⟨mY, hmY0⟩ := lower_of b0.1
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _
      (k.toNat + 1 + mY) ((TauCeti.ModuleTower.quotients _ _).limπ (k.toNat + 1 + mY) X)
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective _ _
      (k.toNat + 1 + mX) ((TauCeti.ModuleTower.quotients _ _).limπ (k.toNat + 1 + mX) Y)
    have ha_low : ∀ t : ℤ, t < -(mX : ℤ) → a.1.coeff t = 0 := by
      intro t ht
      have haLevel := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.zero_le _) ha
      have ha0Level := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.zero_le _) ha0
      have haSame := haLevel.trans ha0Level.symm
      have hdiff : a - a0 ∈ _ :=
        (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff _ _).mp haSame
      have ht0 : t < 0 := by omega
      have h0 : (((a - a0 : _) : LaurentPolynomial (Polynomial R))).coeff t = 0 := hdiff t ht0
      rw [Submodule.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
      rw [h0]
      exact hmX0 t ht
    have hb_low : ∀ t : ℤ, t < -(mY : ℤ) → b.1.coeff t = 0 := by
      intro t ht
      have hbLevel := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.zero_le _) hb
      have hb0Level := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (Nat.zero_le _) hb0
      have hbSame := hbLevel.trans hb0Level.symm
      have hdiff : b - b0 ∈ _ :=
        (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff _ _).mp hbSame
      have ht0 : t < 0 := by omega
      have h0 : (((b - b0 : _) : LaurentPolynomial (Polynomial R))).coeff t = 0 := hdiff t ht0
      rw [Submodule.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
      rw [h0]
      exact hmY0 t ht
    have ha_rep : X.1 (k.toNat + 1 + mY) =
        TauCeti.ModuleTower.quotientsπ _ _ (k.toNat + 1 + mY) a := by
      have ha' := ha.symm
      rw [TauCeti.ModuleTower.limπ_apply] at ha'
      exact ha'
    have hb_rep : Y.1 (k.toNat + 1 + mX) =
        TauCeti.ModuleTower.quotientsπ _ _ (k.toNat + 1 + mX) b := by
      have hb' := hb.symm
      rw [TauCeti.ModuleTower.limπ_apply] at hb'
      exact hb'
    have ha_hom : ∀ (t : ℤ) (jj : ℕ), (a.1.coeff t).coeff jj ≠ 0 →
        (jj : ℤ) * degZ + t * degA = u :=
      a.2
    have hb_hom : ∀ (t : ℤ) (jj : ℕ), (b.1.coeff t).coeff jj ≠ 0 →
        (jj : ℤ) * degZ + t * degA = v :=
      b.2
    have hab : ∀ (kk : ℤ) (jj : ℕ), ((a.1 * b.1).coeff kk).coeff jj ≠ 0 →
        (jj : ℤ) * degZ + kk * degA = u + v := by
      intro kk jj hne
      by_contra hdeg
      apply hne
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro p hp
      rw [Finsupp.sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro q hq
      split_ifs with hpq
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero ?_
        intro rs hrs
        have hrs' : rs.1 + rs.2 = jj := Finset.mem_antidiagonal.mp hrs
        by_contra hprod
        have hra : (a.1.coeff p).coeff rs.1 ≠ 0 := fun h => hprod (by rw [h, zero_mul])
        have hsb : (b.1.coeff q).coeff rs.2 ≠ 0 := fun h => hprod (by rw [h, mul_zero])
        exact hdeg <| by
          calc
            (jj : ℤ) * degZ + kk * degA
                = ((rs.1 + rs.2 : ℕ) : ℤ) * degZ + (p + q) * degA := by rw [hrs', hpq]
            _ = ((rs.1 : ℤ) + (rs.2 : ℤ)) * degZ + (p + q) * degA := by rw [Nat.cast_add]
            _ = ((rs.1 : ℤ) * degZ + p * degA) + ((rs.2 : ℤ) * degZ + q * degA) := by ring
            _ = u + v := by rw [ha_hom p rs.1 hra, hb_hom q rs.2 hsb]
      · exact Polynomial.coeff_zero _
    have hxy_images :
        (laur.degreeEquiv u X : S) * (laur.degreeEquiv v Y : S) ∈ GS (u + v) := by
      rw [hxX, hyY]
      exact laur.mul_mem u v x y
    have htrunc :=
      laur.product_truncation u v X Y (k.toNat + 1) mX mY a b
        (by simpa [Set.mem_ofPred] using hab)
        hxy_images ha_low hb_low ha_rep hb_rep
    have hvals : (laur.degreeEquiv u X : S) * (laur.degreeEquiv v Y : S) =
        (x : S) * (y : S) := by
      rw [hxX, hyY]
    have hpair :
        (⟨(laur.degreeEquiv u X : S) * (laur.degreeEquiv v Y : S), hxy_images⟩ : GS (u + v)) =
          ⟨(x : S) * (y : S), laur.mul_mem u v x y⟩ :=
      Subtype.ext hvals
    have hlim := congrArg (laur.degreeEquiv (u + v)).symm hpair
    have htrunc' :=
      ((congrArg (fun z => z.1 (k.toNat + 1)) hlim).symm).trans htrunc
    have coeff_at {w : ℤ} (hdeg : w = (i : ℤ) * degZ + k * degA) (elem : GS w) {poly : _}
        (hrep : ((laur.degreeEquiv w).symm elem).1 (k.toNat + 1) =
          TauCeti.ModuleTower.quotientsπ (R := R) _ _ (k.toNat + 1) poly) :
        laur.coefficient i k (elem : S) = (poly.1.coeff k).coeff i := by
      subst hdeg
      have hread := laur.coefficient_eq i k ((laur.degreeEquiv _).symm elem) poly hrep
      rw [LinearEquiv.apply_symm_apply] at hread
      exact hread
    have hprod_coeff : ((a.1 * b.1).coeff k).coeff i = 0 := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro p hp
      rw [Finsupp.sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro q hq
      split_ifs with hpq
      · rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero ?_
        intro rs hrs
        have hrs' : rs.1 + rs.2 = i := Finset.mem_antidiagonal.mp hrs
        have hfirst : (a.1.coeff p).coeff rs.1 = 0 := by
          by_cases hdeg : (rs.1 : ℤ) * degZ + p * degA = u
          · have hqge : -(mY : ℤ) ≤ q := by
              by_contra hlt
              exact (Finsupp.mem_support_iff.mp hq) (hb_low q (not_le.mp hlt))
            have hlevel : p.toNat + 1 ≤ k.toNat + 1 + mY := by omega
            have hu : u = (rs.1 : ℤ) * degZ + p * degA := hdeg.symm
            subst hu
            have hdesc := TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hlevel ha
            have hcoord : X.1 (p.toNat + 1) =
                TauCeti.ModuleTower.quotientsπ _ _ (p.toNat + 1) a := by
              have hdesc' := hdesc.symm
              rw [TauCeti.ModuleTower.limπ_apply] at hdesc'
              exact hdesc'
            have hrle : rs.1 ≤ j := by omega
            have hread := laur.coefficient_eq rs.1 p X a hcoord
            rw [LinearEquiv.apply_symm_apply] at hread
            rw [← hread]
            exact hx rs.1 hrle p
          · by_contra hne
            exact hdeg (ha_hom p rs.1 hne)
        rw [hfirst, zero_mul]
      · exact Polynomial.coeff_zero _
    have hval :=
      coeff_at hw ⟨(x : S) * (y : S), laur.mul_mem u v x y⟩ htrunc'
    rw [hval, hprod_coeff]
  · have hxy := laur.mul_mem u v x y
    have hzero := laur.coefficient_eq_zero i k (u + v)
      ((laur.degreeEquiv (u + v)).symm ⟨(x : S) * (y : S), hxy⟩) hw
    rw [LinearEquiv.apply_symm_apply] at hzero
    exact hzero

end HodgeAtoms.BlowupCoefficientRings
