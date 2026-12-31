module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_stationary_term
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.center_stationary_term.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
public section
namespace HodgeAtoms
/-- Permuting the root labels reindexes the unrearranged summands, so the
finite-support sum is symmetric. No Laurent support is asserted here. -/
@[blueprint "center_stationary_sum_symmetric"]
theorem centerStationarySumSymmetric {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (j : Fin (r - 1)) (z : Rˣ) (f : LaurentSeries R) (m : ℤ) :
    (∑ᶠ i : CenterStationaryIndex r,
      centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
        MvPolynomial.X m i * MvPolynomial.C (f.coeff i.inputPower)).IsSymmetric := by
  classical
  intro e
  let reindex (e : Equiv.Perm (Fin r)) : CenterStationaryIndex r → CenterStationaryIndex r :=
    fun i => { i with
      logarithm := fun a => i.logarithm (e a)
      binomial := fun a => i.binomial (e a)
      inverse := fun a => i.inverse (e a)
      stirling := fun a => i.stirling (e.optionCongr a) }
  let E : CenterStationaryIndex r ≃ CenterStationaryIndex r :=
    { toFun := reindex e.symm
      invFun := reindex e
      left_inv := by
        intro i
        cases i
        simp [reindex, Equiv.optionCongr_apply]
      right_inv := by
        intro i
        cases i
        simp [reindex, Equiv.optionCongr_apply] }
  let term (i : CenterStationaryIndex r) : MvPolynomial (Fin r) R :=
    centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
      MvPolynomial.X m i * MvPolynomial.C (f.coeff i.inputPower)
  have hterm (i : CenterStationaryIndex r) :
      MvPolynomial.rename e (term i) = term (E i) := by
    have hmap : MvPolynomial.rename e
        (centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
          MvPolynomial.X m i) =
        centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
          (fun a => MvPolynomial.X (e a)) m i := by
      let Z : MvPolynomial (Fin r) R :=
        ((Units.map MvPolynomial.C.toMonoidHom z : (MvPolynomial (Fin r) R)ˣ) : MvPolynomial (Fin r) R)
      have hop (a : Option (Fin r)) :
          MvPolynomial.rename e (a.elim Z (fun _ => -Z)) = a.elim Z (fun _ => -Z) := by
        cases a <;> simp [Z, Units.coe_map]
      have hz : MvPolynomial.rename e Z = Z := by
        change MvPolynomial.rename e (MvPolynomial.C (z : R)) = MvPolynomial.C (z : R)
        exact MvPolynomial.rename_C e _
      have hzi : MvPolynomial.rename e
          (((Units.map MvPolynomial.C.toMonoidHom z)⁻¹ : (MvPolynomial (Fin r) R)ˣ) : MvPolynomial (Fin r) R) =
          (((Units.map MvPolynomial.C.toMonoidHom z)⁻¹ : (MvPolynomial (Fin r) R)ˣ) : MvPolynomial (Fin r) R) := by
        change MvPolynomial.rename e (MvPolynomial.C (↑(z⁻¹) : R)) = MvPolynomial.C (↑(z⁻¹) : R)
        exact MvPolynomial.rename_C e _
      dsimp only [Z] at hop hz
      rw [centerStationaryTerm_def, centerStationaryTerm_def]
      dsimp only
      split <;> simp_all only [map_zero, map_natCast, map_mul, map_neg, map_sub,
        map_pow, map_prod, map_sum, map_finsuppProd, MvPolynomial.rename_X,
        MvPolynomial.algebraMap_apply, MvPolynomial.rename_C,
        formalGaussianStationaryMoments_coeff, PowerSeries.coeff_monomial,
        Units.coe_map, Units.coe_map_inv, ite_true, map_one]
    have hperm : centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
          (fun a => MvPolynomial.X (e a)) m i =
        centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
          MvPolynomial.X m (E i) := by
      have hlog : (∑ a, (i.logarithm (e.symm a)).sum fun k n => (k + 1) * n) =
          ∑ a, (i.logarithm a).sum fun k n => (k + 1) * n :=
        e.symm.sum_comp (fun a : Fin r => (i.logarithm a).sum fun k n => (k + 1) * n)
      have hbin : (∑ a, (i.binomial (e.symm a) + i.inverse (e.symm a))) =
          ∑ a, (i.binomial a + i.inverse a) := Equiv.sum_comp e.symm (fun a => i.binomial a + i.inverse a)
      have hsti : (∑ a : Option (Fin r), i.stirling (Option.map e.symm a)) =
          ∑ a, i.stirling a := e.symm.optionCongr.sum_comp _
      have hroot : (∑ a, (MvPolynomial.X (e a) : MvPolynomial (Fin r) R)) =
          ∑ a, MvPolynomial.X a := Equiv.sum_comp e (fun a => MvPolynomial.X a)
      have hp (F : Fin r → Fin r → MvPolynomial (Fin r) R) :
          (∏ a, F a (e a)) = ∏ a, F (e.symm a) a := by
        simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp e (fun a => F (e.symm a) a)
      let rat (q : ℚ) : MvPolynomial (Fin r) R := algebraMap ℂ _ (q : ℂ)
      let zi : MvPolynomial (Fin r) R :=
        (((Units.map MvPolynomial.C.toMonoidHom z)⁻¹ : (MvPolynomial (Fin r) R)ˣ) : MvPolynomial (Fin r) R)
      let zz : MvPolynomial (Fin r) R :=
        ((Units.map MvPolynomial.C.toMonoidHom z : (MvPolynomial (Fin r) R)ˣ) : MvPolynomial (Fin r) R)
      have hlogs := hp (fun a b => (i.logarithm a).prod fun k n =>
        (-(MvPolynomial.X b) * zi * (-MvPolynomial.X b) ^ (k + 1) *
          rat ((-1 : ℚ) ^ (k + 2) / (((k + 1 : ℕ) : ℚ) * (k + 2 : ℕ)))) ^ n *
            rat ((n.factorial : ℚ)⁻¹))
      have hhalves := hp (fun a b =>
        rat (PowerSeries.coeff (i.binomial a) (PowerSeries.binomialSeries ℚ (-1/2 : ℚ))) *
          (-MvPolynomial.X b) ^ i.binomial a)
      have hinverses := hp (fun a b =>
        rat (PowerSeries.coeff (i.inverse a)
          (PowerSeries.binomialSeries ℚ (-(i.stirling (some a) : ℚ)))) *
            (-MvPolynomial.X b) ^ i.inverse a)
      have hbernoulli :
          (∏ a : Option (Fin r), rat (PowerSeries.coeff (i.stirling a) bernoulliStirlingStationaryExpansion) *
            (a.elim zz (fun _ => -zz)) ^ i.stirling a) =
          ∏ a : Option (Fin r), rat (PowerSeries.coeff (i.stirling (Option.map e.symm a)) bernoulliStirlingStationaryExpansion) *
            (a.elim zz (fun _ => -zz)) ^ i.stirling (Option.map e.symm a) := by
        simpa only [Equiv.optionCongr_apply, Option.elim_map, Function.comp_def,
          Equiv.symm_apply_apply, Option.map_map, Option.map_id, Option.map_id'] using
          Equiv.prod_comp e.optionCongr (fun a =>
            rat (PowerSeries.coeff (i.stirling (Option.map e.symm a)) bernoulliStirlingStationaryExpansion) *
              (a.elim zz (fun _ => -zz)) ^ i.stirling (Option.map e.symm a))
      dsimp only [rat, zi, zz] at hlogs hhalves hinverses hbernoulli
      rw [centerStationaryTerm_def, centerStationaryTerm_def]
      dsimp only [E, reindex, Equiv.coe_fn_mk]
      simp only [Equiv.optionCongr_apply, Option.map_some, hlog, hbin, hsti, hroot, ← hlogs, ← hhalves, ← hinverses, ← hbernoulli]
    simpa [term, E, reindex] using congrArg
      (fun x => x * MvPolynomial.C (f.coeff i.inputPower)) (hmap.trans hperm)
  change MvPolynomial.rename e (∑ᶠ i, term i) = ∑ᶠ i, term i
  rw [← MvPolynomial.renameEquiv_apply R e, AddEquivClass.map_finsum]
  simp_rw [MvPolynomial.renameEquiv_apply, hterm]
  exact finsum_comp_equiv E
end HodgeAtoms
