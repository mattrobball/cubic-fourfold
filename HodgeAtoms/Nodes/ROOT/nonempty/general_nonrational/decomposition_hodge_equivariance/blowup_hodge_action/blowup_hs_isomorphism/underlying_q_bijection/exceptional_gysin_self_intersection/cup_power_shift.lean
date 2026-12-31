module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cup_power_comparison
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

@[expose] public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Cupping on the right with `-p` shifts the powers of a degree-two class.

Let `T` be a topological space and `p ∈ H²(T; ℚ)`. Write `H^a(T; ℚ) = 0` for `a < 0`, and for
`t ≥ 0` and `y ∈ H^m(T; ℚ)` write `p^t ∪ y` (with `p^0 ∪ y = y`; for `t ≥ 1`, `p^t` is the cup
power of `p` computed with the Tau Ceti cup product and moved to the HodgeConjecture carrier
along the canonical Betti comparison by `localTrivRationalCohomologyPowers`), and `∪` is
`rationalCohomologyCupOnHC`). Then for every `l ≥ 0`, every integer `m` and every
`y ∈ H^m(T; ℚ)`, `(p^l ∪ y) ∪ (-p) = -(p^{l+1} ∪ y)` in `H^{2l+m+2}(T; ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.cup_power_shift"]
theorem exceptional_gysin_cup_power_shift (T : TopCat.{0}) (p : Cohomology ℚ T 2) :
    let pPow := localTrivRationalCohomologyPowers T p
    let Hq (T' : TopCat.{0}) (m : ℤ) : ModuleCat ℚ :=
      if _h : 0 ≤ m then Cohomology ℚ T' m.toNat else ModuleCat.of ℚ PUnit
    let mulPPow (t : ℕ) (m : ℤ) (x : (Hq T m : Type)) :
        (Hq T (2 * (t : ℤ) + m) : Type) :=
      if hm : 0 ≤ m then
        let xm : Cohomology ℚ T m.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom x
        let h2m : 0 ≤ 2 * (t : ℤ) + m := by omega
        let res : Cohomology ℚ T (2 * (t : ℤ) + m).toNat :=
          if ht : t = 0 then
            Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) (by omega)) xm
          else
            let pow : Cohomology ℚ T (2 * t) :=
              Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) (by omega)) (pPow (t - 1))
            Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) (by omega))
              (rationalCohomologyCupOnHC T (2 * t) m.toNat pow xm)
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m).symm).hom res
      else 0
    let mulRight (c : Cohomology ℚ T 2) (a b : ℤ) (hab : a + 2 = b) (x : (Hq T a : Type)) :
        (Hq T b : Type) :=
      if ha : 0 ≤ a then
        let xa : Cohomology ℚ T a.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ha)).hom x
        let hb : 0 ≤ b := by omega
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hb).symm).hom
          (Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) (by omega))
            (rationalCohomologyCupOnHC T a.toNat 2 xa c))
      else 0
    ∀ (l : ℕ) (m a b : ℤ) (ha : 2 * (l : ℤ) + m = a) (hab : a + 2 = b)
      (hb : 2 * ((l + 1 : ℕ) : ℤ) + m = b) (y : (Hq T m : Type)),
      mulRight (-p) a b hab ((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq T) ha)).hom
          (mulPPow l m y)) =
        -((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq T) hb)).hom (mulPPow (l + 1) m y)) := by
  intro pPow Hq mulPPow mulRight l m a b ha hab hb y
  have lof_cast : ∀ {i j : ℕ} (h : i = j)
      (z : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) i : Type)),
      DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j
          (Eq.mp (congrArg (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) h) z)
        = DirectSum.of _ i z := by
    intro i j h z
    cases h
    rfl
  have e_cast : ∀ {i j : ℕ} (h : i = j) (x : Cohomology ℚ T i),
      rationalCohomologyTauCetiEquiv T j
          (Eq.mp (congrArg (fun k => (Cohomology ℚ T k : Type)) h) x)
        = Eq.mp (congrArg (fun k => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k : Type)) h)
            (rationalCohomologyTauCetiEquiv T i x) := by
    intro i j h x
    cases h
    rfl
  have castHC_zero : ∀ {i j : ℕ} (h : i = j),
      Eq.mp (congrArg (fun k => (Cohomology ℚ T k : Type)) h) (0 : Cohomology ℚ T i) = 0 := by
    intro i j h
    cases h
    rfl
  have lof_eqToHom_nat : ∀ {i j : ℕ} (hij : i = j)
      (h : Cohomology ℚ T i = Cohomology ℚ T j) (x : Cohomology ℚ T i),
      DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j
          (rationalCohomologyTauCetiEquiv T j ((eqToHom h).hom x))
        = DirectSum.of _ i (rationalCohomologyTauCetiEquiv T i x) := by
    intro i j hij h x
    cases hij
    rfl
  have eqToHom_comp_apply : ∀ {M N P : ModuleCat ℚ} (hp : M = N) (hq : N = P) (x : (M : Type)),
      (eqToHom hq).hom ((eqToHom hp).hom x) = (eqToHom (hp.trans hq)).hom x := by
    intro M N P hp hq x
    cases hp
    cases hq
    rfl
  have cup_cast : ∀ {a b i j : ℕ} (h : i = j) (hij : a + b = i) (hjj : a + b = j)
      (u : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) a : Type))
      (v : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) b : Type)),
      Eq.mp (congrArg (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) h)
          (T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom a b i hij u v)
        = T.singularCup ℚ (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
            (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom a b j hjj u v := by
    intro a b i j h hij hjj u v
    cases h
    rfl
  have hμ : (β_ (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)).hom ≫
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom =
      (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom := by
    show (β_ (MonoidalCategoryStruct.tensorUnit (ModuleCat ℚ))
        (MonoidalCategoryStruct.tensorUnit (ModuleCat ℚ))).hom ≫
        (MonoidalCategoryStruct.leftUnitor (MonoidalCategoryStruct.tensorUnit (ModuleCat ℚ))).hom =
      (MonoidalCategoryStruct.leftUnitor (MonoidalCategoryStruct.tensorUnit (ModuleCat ℚ))).hom
    rw [braiding_tensorUnit_left]
    monoidal_coherence
  have hcomm : ∀ (u : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m.toNat : Type))
      (v : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 : Type)),
      DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) m.toNat u *
          DirectSum.of _ 2 v
        = DirectSum.of _ 2 v *
          DirectSum.of _ m.toNat u := by
    intro u v
    rw [(singularCohomologyCupAlgebra T ℚ).1, (singularCohomologyCupAlgebra T ℚ).1]
    have hg := TopCat.singularCup_gradedComm_tensorUnit T ℚ hμ
      (show 2 + m.toNat = m.toNat + 2 by omega) v u
    have hsign : ((-1 : ℤ) ^ (2 * m.toNat)) = 1 := by
      rw [pow_mul]
      simp
    rw [hsign, one_smul] at hg
    refine (congrArg (DirectSum.of
      (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) (m.toNat + 2)) hg).trans ?_
    rw [← lof_cast (show 2 + m.toNat = m.toNat + 2 by omega),
      cup_cast (show 2 + m.toNat = m.toNat + 2 by omega) rfl
        (show 2 + m.toNat = m.toNat + 2 by omega)]
    rfl
  have hinj_gen : ∀ {M N : ModuleCat ℚ} (h : M = N), Function.Injective (eqToHom h).hom := by
    intro M N h
    exact (Iso.toLinearEquiv (eqToIso h)).injective
  have cupHC_zero_left : ∀ {i j : ℕ} (b : Cohomology ℚ T j),
      rationalCohomologyCupOnHC T i j 0 b = 0 := by
    intro i j b
    apply (rationalCohomologyTauCetiEquiv T (i + j)).injective
    rw [rationalCohomologyTauCetiEquiv_cup]
    simp
  by_cases hm : 0 ≤ m
  · subst a
    subst b
    dsimp only [mulPPow, mulRight, Hq]
    have ha0 : 0 ≤ 2 * (l : ℤ) + m := by omega
    have hb0 : 0 ≤ 2 * ((l + 1 : ℕ) : ℤ) + m := by omega
    simp only [dite_eq_left hm, dite_eq_left ha0]
    apply hinj_gen (dite_eq_left hb0)
    by_cases hl : l = 0
    · subst hl
      simp only [dite_eq_left trivial,
        dite_eq_right (show ¬ ((0 + 1 : ℕ) = 0) by omega)]
      have hpow2 : DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))
            (2 * (0 + 1))
            (rationalCohomologyTauCetiEquiv T (2 * (0 + 1)) (pPow 0))
          = (DirectSum.of _ 2 (rationalCohomologyTauCetiEquiv T 2 p)) ^ (0 + 1) :=
        rationalCohomologyCupOnHC_pow_comparison T p 0
      apply (rationalCohomologyTauCetiEquiv T _).injective
      have key : ∀ (j : ℕ) (z w : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)),
          DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j z =
            DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j w → z = w :=
        fun j z w h => DirectSum.of_injective j h
      apply key
      simp only [map_neg, eqToHom_comp_apply]
      repeat rw [lof_eqToHom_nat (show (2 * ↑((0 : ℕ) + 1) + m).toNat = (2 * ↑((0 : ℕ) + 1) + m).toNat by rfl)]
      repeat rw [e_cast]
      repeat rw [lof_cast]
      repeat rw [rationalCohomologyTauCetiEquiv_cup]
      repeat rw [← (singularCohomologyCupAlgebra T ℚ).1]
      rw [lof_eqToHom_nat (show (2 * ↑(0 : ℕ) + m).toNat = (2 * ↑(0 : ℕ) + m).toNat by rfl)]
      repeat rw [e_cast]
      repeat rw [lof_cast]
      simp only [hpow2, map_neg]
      all_goals try omega
      set P : DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) :=
        DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
          (rationalCohomologyTauCetiEquiv T 2 p) with hP
      set Y : DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) :=
        DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) m.toNat
          (rationalCohomologyTauCetiEquiv T m.toNat ((ModuleCat.Hom.hom (@eqToHom (ModuleCat ℚ) _ (Hq T m) (Cohomology ℚ T m.toNat) (dite_eq_left hm))) y)) with hY
      exact calc
        Y * (-P) = -(Y * P) := mul_neg (α := DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))) Y P
        _ = -(P * Y) := congrArg Neg.neg (hcomm _ _)
        _ = -((P ^ (0 + 1)) * Y) := by rw [pow_one]
    · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      simp only [dite_eq_right (show ¬ ((l' + 1 : ℕ) = 0) by omega),
        dite_eq_right (show ¬ ((l' + 1 + 1 : ℕ) = 0) by omega)]
      have hpow1 : DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))
            (2 * (l'.succ - 1 + 1))
            (rationalCohomologyTauCetiEquiv T (2 * (l'.succ - 1 + 1)) (pPow (l'.succ - 1)))
          = (DirectSum.of _ 2 (rationalCohomologyTauCetiEquiv T 2 p)) ^ l'.succ :=
        rationalCohomologyCupOnHC_pow_comparison T p l'
      have hpow2 : DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))
            (2 * (l'.succ + 1 - 1 + 1))
            (rationalCohomologyTauCetiEquiv T (2 * (l'.succ + 1 - 1 + 1)) (pPow (l'.succ + 1 - 1)))
          = (DirectSum.of _ 2 (rationalCohomologyTauCetiEquiv T 2 p)) ^ (l'.succ + 1) :=
        rationalCohomologyCupOnHC_pow_comparison T p (l' + 1)
      apply (rationalCohomologyTauCetiEquiv T _).injective
      have key : ∀ (j : ℕ) (z w : (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)),
          DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j z =
            DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) j w → z = w :=
        fun j z w h => DirectSum.of_injective j h
      apply key
      simp only [map_neg, eqToHom_comp_apply,
        lof_eqToHom_nat (show (2 * ↑(l'.succ + 1) + m).toNat = (2 * ↑(l'.succ + 1) + m).toNat by rfl)]
      repeat rw [e_cast]
      repeat rw [lof_cast]
      repeat rw [rationalCohomologyTauCetiEquiv_cup]
      repeat rw [← (singularCohomologyCupAlgebra T ℚ).1]
      rw [lof_eqToHom_nat (show (2 * ↑l'.succ + m).toNat = (2 * ↑l'.succ + m).toNat by rfl)]
      repeat rw [e_cast]
      repeat rw [lof_cast]
      repeat rw [rationalCohomologyTauCetiEquiv_cup]
      repeat rw [← (singularCohomologyCupAlgebra T ℚ).1]
      rw [e_cast (show 2 * ((l'.succ - 1) + 1) = 2 * l'.succ by omega), lof_cast]
      simp only [hpow1, hpow2, map_neg]
      all_goals
        first
          | omega
          | simp only [pow_succ, mul_assoc]
      set P : DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) :=
        DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2
          (rationalCohomologyTauCetiEquiv T 2 p) with hP
      set Y : DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) :=
        DirectSum.of (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) m.toNat
          (rationalCohomologyTauCetiEquiv T m.toNat ((ModuleCat.Hom.hom (@eqToHom (ModuleCat ℚ) _ (Hq T m) (Cohomology ℚ T m.toNat) (dite_eq_left hm))) y)) with hY
      exact calc
        (P ^ l') * (P * (Y * (-P))) = (P ^ l') * (P * (-(Y * P))) :=
          congrArg (fun z => (P ^ l') * (P * z)) (mul_neg (α := DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))) Y P)
        _ = (P ^ l') * (P * (-(P * Y))) :=
          congrArg (fun z => (P ^ l') * (P * (-z))) (hcomm _ _)
        _ = (P ^ l') * (-(P * (P * Y))) :=
          congrArg (fun z => (P ^ l') * z) (mul_neg (α := DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))) P (P * Y))
        _ = -((P ^ l') * (P * (P * Y))) := mul_neg (α := DirectSum ℕ (fun n => (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))) (P ^ l') (P * (P * Y))
  · subst a
    subst b
    dsimp only [mulPPow, mulRight, Hq]
    by_cases ha0 : 0 ≤ 2 * (l : ℤ) + m
    · simp only [dite_eq_right hm, dite_eq_left ha0]
      simp only [map_zero, cupHC_zero_left, neg_zero]
      exact (congrArg (@eqToHom (ModuleCat ℚ) _ _ _
          (dite_eq_left (show 0 ≤ 2 * ↑(l + 1) + m by omega)).symm).hom
        (castHC_zero (show ((2 * ↑l + m).toNat + 2) = (2 * ↑(l + 1) + m).toNat by omega))).trans
        (map_zero _)
    · simp only [dite_eq_right hm, dite_eq_right ha0]
      simp

end HodgeAtoms
