module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.novikov_coeff_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_weight_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.loop_slice_ext
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.HahnSeries.Map

public noncomputable section

namespace HodgeAtoms

open TauCeti
open scoped BigOperators

set_option autoImplicit false
set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

local notation "e[" p' "," L' "," t "]" =>
  NovikovSeries.single (Prod.fst t) (TauCeti.SuperMvPowerSeries.monomial p'
    (AlgHom.id L' L') (Prod.snd t) 1)

/-- Curve-weight chain rule for a loop bulk substitution `σ` on `𝒮(p, e, A∞)` along an arbitrary
additive weight `μ : D →+ ℂ`. -/
theorem divisorBlowup_loopCurveWeight_chain
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (μ : D →+ ℂ)
    (F : K → 𝒮(p, e, LaurentSeries ℂ))
    (hF0 : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hFpar : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, e, A∞) →+* 𝒮(p, e, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p e F f (σ f)) :
    let ι : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let Dμ := eulerWeightOp p e ι (μ.comp (AddMonoidHom.fst D (K →₀ ℕ)))
    let embSCoeff : LaurentSeries ℂ →+* A∞ :=
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let V : K → 𝒮(p, e, A∞) := fun i => (novikovSuper_coeff_map p e embSCoeff).choose (F i)
    let tw (x : 𝒮(p, e, A∞)) : 𝒮(p, e, A∞) :=
      { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id _ _) (x.coeff d)
        finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
          ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
    let DL (a : K) (x : 𝒮(p, e, A∞)) : 𝒮(p, e, A∞) :=
      { coeff := fun d =>
          if p a = 1 then
            SuperMvPowerSeries.twist p (AlgHom.id _ _) (SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (x.coeff d))
          else SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (x.coeff d)
        finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
          ⟨fun h0 => hd.1 (by split_ifs <;> simp [h0]), hd.2⟩ }
    (∀ i d m, ((V i).coeff d).coeff m = embSCoeff (((F i).coeff d).coeff m)) ∧
    (∀ i d m, (((Dμ (V i)).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i) ∧
    (∀ (c : A∞) (g : 𝒮(p, e, A∞)), σ (c • g) = c • σ g) ∧
    (∀ g, σ (tw g) = tw (σ g)) ∧
    (∀ g, Dμ (σ g) = σ (Dμ g) + ∑ a : K, Dμ (V a) * σ (DL a g)) := by
  classical
  classical
  intro ι Dμ embSCoeff V tw DL
  let novikovTwist {A : Type} [CommRing A] : 𝒮(p, e, A) →+* 𝒮(p, e, A) :=
    { toFun := fun x =>
        { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff d)
          finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      map_one' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A A) ((1 : 𝒮(p, e, A)).coeff d) =
          (1 : 𝒮(p, e, A)).coeff d
        by_cases hd : d = 0
        · subst hd; rw [NovikovSeries.coeff_one, ite_eq_left rfl, map_one]
        · rw [NovikovSeries.coeff_one, ite_eq_right hd, map_zero]
      map_mul' := fun x y => NovikovSeries.ext fun d => by
        classical
        let s := (NovikovSeries.finite_setOf_add_eq x y d).toFinset
        have hs1 : ∀ q ∈ s, q.1 + q.2 = d := fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1
        have hs2 : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 → (u, v) ∈ s :=
          fun u v huv hu hv => (Set.Finite.mem_toFinset _).2 ⟨huv, hu, hv⟩
        have hs3 : ∀ u v, u + v = d →
            SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff u) ≠ 0 →
            SuperMvPowerSeries.twist p (AlgHom.id A A) (y.coeff v) ≠ 0 → (u, v) ∈ s :=
          fun u v huv hu hv => hs2 u v huv (fun h => hu (by rw [h, map_zero]))
            (fun h => hv (by rw [h, map_zero]))
        show SuperMvPowerSeries.twist p (AlgHom.id A A) ((x * y).coeff d) = _
        rw [NovikovSeries.coeff_mul_eq_sum hs1 hs2, map_sum]
        change ∑ q ∈ s, SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff q.1 * y.coeff q.2) = _
        rw [NovikovSeries.coeff_mul_eq_sum hs1 hs3]
        exact Finset.sum_congr rfl fun q _ => map_mul _ _ _
      map_zero' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A A) ((0 : 𝒮(p, e, A)).coeff d) = 0
        rw [NovikovSeries.coeff_zero, map_zero]
      map_add' := fun x y => NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A A) ((x + y).coeff d) = _
        rw [NovikovSeries.coeff_add, map_add]; rfl }
  have novikovTwist_coeff : ∀ {A : Type} [CommRing A] (x : 𝒮(p, e, A)) (d : D) (m : K →₀ ℕ),
      ((novikovTwist x).coeff d).coeff m = ((-1 : ℤˣ) ^ oddDegree p m) • (x.coeff d).coeff m := by
    intro A _ x d m
    show (SuperMvPowerSeries.twist p (AlgHom.id A A) (x.coeff d)).coeff m = _
    rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
  have novikovTwist_smul : ∀ {A : Type} [CommRing A] (c : A) (x : 𝒮(p, e, A)),
      novikovTwist (c • x) = c • novikovTwist x := by
    intro A _ c x
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [novikovTwist_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
      NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, novikovTwist_coeff]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p m) with h | h <;> simp [h]
  have novikovTwist_of_parity : ∀ {A : Type} [CommRing A] (q : ZMod 2) (x : 𝒮(p, e, A)),
      (∀ d m, (x.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = q) →
      novikovTwist x = (if q = 1 then (-1 : ℤˣ) else 1) • x := by
    intro A _ q x hx
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [novikovTwist_coeff]
    by_cases h0 : (x.coeff d).coeff m = 0
    · rw [h0, smul_zero]
      rcases Int.units_eq_one_or (if q = 1 then (-1 : ℤˣ) else 1) with hu | hu
      · rw [hu, one_smul, h0]
      · rw [hu, Units.neg_smul, one_smul, NovikovSeries.coeff_neg, SuperMvPowerSeries.coeff_neg,
          h0, neg_zero]
    · have hq : (oddDegree p m : ZMod 2) = q := hx d m h0
      have hpow : ((-1 : ℤˣ) ^ oddDegree p m) = (if q = 1 then (-1 : ℤˣ) else 1) := by
        have hz2 : ∀ q' : ZMod 2, q' = 0 ∨ q' = 1 := by decide
        rcases hz2 q with rfl | rfl
        · rw [ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)]
          have hev : Even (oddDegree p m) := by
            rcases Nat.even_or_odd (oddDegree p m) with h | h
            · exact h
            · exfalso
              have h1 : (oddDegree p m : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr h
              rw [h1] at hq; exact absurd hq (by decide)
          exact hev.neg_one_pow
        · rw [ite_eq_left rfl]
          have hodd : Odd (oddDegree p m) := ZMod.natCast_eq_one_iff_odd.mp hq
          exact hodd.neg_one_pow
      rw [hpow]
      rcases Int.units_eq_one_or (if q = 1 then (-1 : ℤˣ) else 1) with hu | hu
      · rw [hu, one_smul, one_smul]
      · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
          NovikovSeries.coeff_neg, SuperMvPowerSeries.coeff_neg]
  have novikovSuper_comm_even : ∀ (z y : 𝒮(p, e, LaurentSeries ℂ)),
      (∀ d m, (y.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = 0) →
      z * y = y * z := by
    intro z y hy
    classical
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs : ∀ q : D × D, q ∈ s ↔ q.1 + q.2 = d := fun _ => Set.Finite.mem_toFinset _
    rw [novikovSuper_coeff_mul z y d s hs hm, novikovSuper_coeff_mul y z d s hs hm]
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun q hq => (hs _).mpr ((add_comm q.2 q.1).trans ((hs q).mp hq)))
      (fun q hq => (hs _).mpr ((add_comm q.2 q.1).trans ((hs q).mp hq)))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun q _ => ?_)
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun r hr => Finset.HasAntidiagonal.mem_antidiagonal.mpr
        ((add_comm r.2 r.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)))
      (fun r hr => Finset.HasAntidiagonal.mem_antidiagonal.mpr
        ((add_comm r.2 r.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun r hr => ?_)
    by_cases hy0 : (y.coeff q.2).coeff r.2 = 0
    · dsimp only [Prod.swap]; rw [hy0, mul_zero, zero_mul, smul_zero, smul_zero]
    · have hpar := hy q.2 r.2 hy0
      have hev : Even (oddDegree p r.2) := by
        rcases Nat.even_or_odd (oddDegree p r.2) with h | h
        · exact h
        · exfalso
          have h1 : (oddDegree p r.2 : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr h
          rw [h1] at hpar; exact absurd hpar (by decide)
      have hkos : koszulExponent p r.1 r.2 + koszulExponent p r.2 r.1 =
          oddDegree p r.1 * oddDegree p r.2 :=
        koszulExponent_add_swap p (Finset.HasAntidiagonal.mem_antidiagonal.mp hr ▸ hm)
      have hsign : (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 = (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 := by
        have hprod : (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 = 1 := by
          rw [← pow_add, hkos]
          exact (Even.mul_left hev _).neg_one_pow
        calc (-1 : ℤˣ) ^ koszulExponent p r.1 r.2
            = (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 *
                ((-1 : ℤˣ) ^ koszulExponent p r.2 r.1 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1) := by
              rw [← pow_two, Int.units_sq, mul_one]
          _ = ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1) *
                (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 := by rw [mul_assoc]
          _ = (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 := by rw [hprod, one_mul]
      dsimp only [Prod.swap]
      rw [hsign, mul_comm ((z.coeff q.1).coeff r.1)]
  have novikovSuper_comm_odd : ∀ (z y : 𝒮(p, e, LaurentSeries ℂ)),
      (∀ d m, (y.coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = 1) →
      z * y = y * novikovTwist z := by
    intro z y hy
    classical
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs : ∀ q : D × D, q ∈ s ↔ q.1 + q.2 = d := fun _ => Set.Finite.mem_toFinset _
    rw [novikovSuper_coeff_mul z y d s hs hm, novikovSuper_coeff_mul y (novikovTwist z) d s hs hm]
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun q hq => (hs _).mpr ((add_comm q.2 q.1).trans ((hs q).mp hq)))
      (fun q hq => (hs _).mpr ((add_comm q.2 q.1).trans ((hs q).mp hq)))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun q _ => ?_)
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun r hr => Finset.HasAntidiagonal.mem_antidiagonal.mpr
        ((add_comm r.2 r.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)))
      (fun r hr => Finset.HasAntidiagonal.mem_antidiagonal.mpr
        ((add_comm r.2 r.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun r hr => ?_)
    by_cases hy0 : (y.coeff q.2).coeff r.2 = 0
    · dsimp only [Prod.swap]; rw [novikovTwist_coeff, hy0, mul_zero, zero_mul, smul_zero, smul_zero]
    · have hodd : Odd (oddDegree p r.2) := ZMod.natCast_eq_one_iff_odd.mp (hy q.2 r.2 hy0)
      have hkos : koszulExponent p r.1 r.2 + koszulExponent p r.2 r.1 =
          oddDegree p r.1 * oddDegree p r.2 :=
        koszulExponent_add_swap p (Finset.HasAntidiagonal.mem_antidiagonal.mp hr ▸ hm)
      have hsign : (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 =
          (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 * (-1 : ℤˣ) ^ oddDegree p r.1 := by
        have h1 : (-1 : ℤˣ) ^ (oddDegree p r.1 * oddDegree p r.2) = (-1 : ℤˣ) ^ oddDegree p r.1 := by
          obtain ⟨k, hk⟩ := hodd
          rw [hk, mul_add, mul_one, pow_add, mul_left_comm, pow_mul]
          simp
        have hprod : (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 =
            (-1 : ℤˣ) ^ oddDegree p r.1 := by
          rw [← pow_add, hkos, h1]
        calc (-1 : ℤˣ) ^ koszulExponent p r.1 r.2
            = (-1 : ℤˣ) ^ koszulExponent p r.1 r.2 *
                ((-1 : ℤˣ) ^ koszulExponent p r.2 r.1 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1) := by
              rw [← pow_two, Int.units_sq, mul_one]
          _ = ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2 * (-1 : ℤˣ) ^ koszulExponent p r.2 r.1) *
                (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 := by rw [mul_assoc]
          _ = (-1 : ℤˣ) ^ koszulExponent p r.2 r.1 * (-1 : ℤˣ) ^ oddDegree p r.1 := by
              rw [hprod, mul_comm]
      dsimp only [Prod.swap]
      rw [novikovTwist_coeff, hsign, mul_smul, mul_comm ((z.coeff q.1).coeff r.1)]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p r.1) with h | h
      · rw [h, one_smul, one_smul]
      · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
        congr 1
        ring
  let novikovRightDeriv {A : Type} [CommRing A] (a : K) : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    { toFun := fun x =>
        { coeff := fun d => SuperMvPowerSeries.pderiv p (AlgHom.id A A) a (x.coeff d)
          finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      map_add' := fun x y => NovikovSeries.ext fun d => map_add _ (x.coeff d) (y.coeff d)
      map_smul' := fun c x => NovikovSeries.ext fun d => map_smul _ c (x.coeff d) }
  let novikovLeftDerivOp {A : Type} [CommRing A] (a : K) : 𝒮(p, e, A) →ₗ[A] 𝒮(p, e, A) :=
    { toFun := fun x =>
        if p a = 1 then novikovTwist (novikovRightDeriv a x) else novikovRightDeriv a x
      map_add' := fun x y => by split_ifs <;> simp [map_add]
      map_smul' := fun c x => by
        split_ifs
        · rw [map_smul, novikovTwist_smul]; rfl
        · exact map_smul _ c x }
  have hnov : ∀ (σ₀ : 𝒮(p, e, LaurentSeries ℂ) →+* 𝒮(p, e, LaurentSeries ℂ)),
      (∀ g, NovikovSuperSubstitution p e F g (σ₀ g)) →
      let Dμ₀ := eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ)
        (μ.comp (AddMonoidHom.fst D (K →₀ ℕ)))
      (∀ g, Dμ₀ (σ₀ g) = σ₀ (Dμ₀ g) + ∑ a : K, σ₀ (novikovRightDeriv a g) * Dμ₀ (F a)) ∧
      (∀ g, Dμ₀ (σ₀ g) = σ₀ (Dμ₀ g) + ∑ a : K, Dμ₀ (F a) * σ₀ (novikovLeftDerivOp a g)) ∧
      (∀ g, σ₀ (novikovTwist g) = novikovTwist (σ₀ g)) := by
    intro σ hσ Dμ
    classical
    have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
      HahnSeries.ext (funext fun k => by
        have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
        exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
    obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hFpar
    obtain ⟨σ₀, hσ₀, hσsmul, hσmon, hfd⟩ := novikovSuperSubstitution_ringHom hpos hfin F hF0 hs hq
    have hσ_eq : ∀ g, σ g = σ₀ g := fun g =>
      NovikovSuperSubstitution_unique_output p e F g (σ g) (σ₀ g) (hσ g) (hσ₀ g)
    have hσsmul' : ∀ (c : LaurentSeries ℂ) (g : 𝒮(p, e, LaurentSeries ℂ)), σ (c • g) = c • σ g := by
      intro c g; rw [hσ_eq, hσ_eq]; exact hσsmul c g
    have hσmon' : ∀ t : D × (K →₀ ℕ), σ e[p, LaurentSeries ℂ, t] =
        NovikovSeries.single t.1 1 *
          ((t.2.support.sort (· ≤ ·)).map fun i => F i ^ t.2 i).prod := by
      intro t; rw [hσ_eq]; exact hσmon t
    have hfd' : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, LaurentSeries ℂ),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n := by
      intro d n
      obtain ⟨s, hs'⟩ := hfd d n
      exact ⟨s, fun f f' hEq => by rw [hσ_eq, hσ_eq]; exact hs' f f' hEq⟩
    let eL : D → LaurentSeries ℂ := fun d => HahnSeries.C (μ d)
    have hDμ_coeff : ∀ (h : 𝒮(p, e, LaurentSeries ℂ)) d m,
        ((Dμ h).coeff d).coeff m = eL d • (h.coeff d).coeff m := fun h d m => by
      rw [eulerWeightOp_coeff]; exact (smul_eq_mul _ _).symm
    let Wlin : 𝒮(p, e, LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p, e, LaurentSeries ℂ) :=
      { toFun := Dμ
        map_add' := fun x y => map_add Dμ x y
        map_smul' := fun c h => by
          refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
          change ((Dμ (c • h)).coeff d).coeff m = ((c • Dμ h).coeff d).coeff m
          rw [hDμ_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, hDμ_coeff,
            smul_smul, smul_smul, mul_comm] }
    have habsL : ∀ (c : LaurentSeries ℂ) (x y : 𝒮(p, e, LaurentSeries ℂ)),
        (c • x) * y = c • (x * y) := fun c x y => by
      rw [(novikovSuper_smul_eq_mul c x).1, mul_assoc, ← (novikovSuper_smul_eq_mul c (x * y)).1]
    have hZ : ∀ z : 𝒮(p, e, LaurentSeries ℂ), (-1 : ℤˣ) • z = -z := fun z => by
      rw [Units.smul_def]; exact neg_one_smul ℤ z
    have habsU : ∀ (u : ℤˣ) (x y : 𝒮(p, e, LaurentSeries ℂ)), (u • x) * y = u • (x * y) := fun u x y => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · rw [hZ, hZ]; exact HasDistribNeg.neg_mul x y
    have habsU' : ∀ (u : ℤˣ) (x y : 𝒮(p, e, LaurentSeries ℂ)), x * (u • y) = u • (x * y) := fun u x y => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · rw [hZ, hZ]; exact HasDistribNeg.mul_neg x y
    have hWlin_single : ∀ (d : D) (y : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))),
        Wlin (NovikovSeries.single d y) = eL d • NovikovSeries.single d y := fun d y => by
      refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m => ?_)
      show ((Dμ (NovikovSeries.single d y)).coeff d').coeff m = _
      rw [hDμ_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
      by_cases hd : d' = d
      · subst hd; rw [NovikovSeries.coeff_single_same]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, smul_zero, smul_zero]
    have hDLb_single : ∀ (b : K) (d : D)
        (y : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))),
        novikovRightDeriv b (NovikovSeries.single d y) =
          NovikovSeries.single d (SuperMvPowerSeries.pderiv p (AlgHom.id _ _) b y) := fun b d y => by
      refine NovikovSeries.ext fun d' => ?_
      show SuperMvPowerSeries.pderiv p (AlgHom.id _ _) b ((NovikovSeries.single d y).coeff d') = _
      by_cases hd : d' = d
      · subst hd; rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same]
      · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd, map_zero]
    have hσXf (a : K) : σ e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] = F a := by
      rw [hσmon' (0, Finsupp.single a 1)]
      rw [Finsupp.support_single a one_ne_zero, Finset.sort_singleton, List.map_singleton,
        List.prod_singleton, Finsupp.single_eq_same, pow_one]
      have h1 : (NovikovSeries.single (0 : D) (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
          𝒮(p, e, LaurentSeries ℂ)) = 1 := by
        refine NovikovSeries.ext fun d => ?_
        by_cases hd : d = 0
        · subst hd; rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_one, ite_eq_left rfl]
        · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_one, ite_eq_right hd]
      rw [h1, one_mul]
    have hσbase (d : D) : σ (NovikovSeries.single d 1) = NovikovSeries.single d 1 := by
      have h := hσmon' (d, 0)
      have h0 : (NovikovSeries.single d 1 : 𝒮(p, e, LaurentSeries ℂ)) = e[p, LaurentSeries ℂ, (d, 0)] :=
        congrArg (NovikovSeries.single d) (SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => by
          rw [SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_monomial hm])
      calc σ (NovikovSeries.single d 1)
          = σ (e[p, LaurentSeries ℂ, (d, 0)]) := congrArg σ h0
        _ = NovikovSeries.single d 1 *
              (List.map (fun i => F i ^ (0 : K →₀ ℕ) i) ((0 : K →₀ ℕ).support.sort (· ≤ ·))).prod := h
        _ = NovikovSeries.single d 1 := by simp
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hpderiv_mul_X (b a : K)
        (x : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
        SuperMvPowerSeries.pderiv p (AlgHom.id _ _) b
            (x * SuperMvPowerSeries.X p (AlgHom.id _ _) a) =
          (if b = a then x else 0) +
            (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
              (SuperMvPowerSeries.pderiv p (AlgHom.id _ _) b x *
                SuperMvPowerSeries.X p (AlgHom.id _ _) a) := by
      rcases hz2 (p b) with hb | hb
      · rw [SuperMvPowerSeries.pderiv_mul_of_even hb]
        by_cases h : b = a
        · subst h; rw [SuperMvPowerSeries.pderiv_X]; simp [hb]
        · rw [SuperMvPowerSeries.pderiv_X_of_ne (fun h' => h h'.symm), hb]; simp [h]
      · rw [SuperMvPowerSeries.pderiv_mul_of_odd hb]
        by_cases h : b = a
        · subst h
          rw [SuperMvPowerSeries.pderiv_X, ite_eq_left rfl, SuperMvPowerSeries.twist_X_of_odd hb]
          simp [hb, Units.neg_smul]
        · rw [SuperMvPowerSeries.pderiv_X_of_ne (fun h' => h h'.symm), mul_zero, zero_add,
            ite_eq_right h]
          rcases hz2 (p a) with ha0 | ha1
          · rw [SuperMvPowerSeries.twist_X_of_even ha0]; simp [ha0, hb]
          · rw [SuperMvPowerSeries.twist_X_of_odd ha1]; simp [ha1, hb, Units.neg_smul]
    have hsnuσ (u : ℤˣ) (X : 𝒮(p, e, LaurentSeries ℂ)) : σ (u • X) = u • σ X := by
      rw [Units.smul_def, Units.smul_def]; exact map_zsmul σ (↑u) X
    have hsnu (u : ℤˣ) (d : D)
        (y : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
        (NovikovSeries.single d (u • y) : 𝒮(p, e, LaurentSeries ℂ)) =
          u • NovikovSeries.single d y := by
      let shom : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) →+
          𝒮(p, e, LaurentSeries ℂ) :=
        { toFun := NovikovSeries.single d, map_zero' := NovikovSeries.single_zero d,
          map_add' := NovikovSeries.single_add d }
      rw [Units.smul_def u y, Units.smul_def u (NovikovSeries.single d y)]
      exact map_zsmul shom (↑u) y
    have hsingle_if (d : D) (b a : K)
        (x : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) :
        (NovikovSeries.single d (if b = a then x else 0) : 𝒮(p, e, LaurentSeries ℂ)) =
          if b = a then NovikovSeries.single d x else 0 := by
      by_cases h : b = a <;> simp [h, NovikovSeries.single_zero]
    have htau (b a : K) :
        (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) *
          (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) = 1 := by
      rw [← pow_two]; exact Int.units_sq _
    have hkos_max {a : K} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
        koszulExponent p m₁ (Finsupp.single a 1) = 0 := by
      rw [koszulExponent_apply]
      apply Finset.sum_eq_zero; intro γ _
      dsimp only
      rw [Finsupp.sum_single_index (by simp)]
      by_cases hcond : a < γ ∧ p γ = 1 ∧ p a = 1
      · rw [ite_eq_left hcond, one_mul]
        by_cases hγ : γ ∈ m₁.support
        · exact absurd hcond.1 (not_lt.mpr (hsupp γ hγ))
        · by_contra h; exact hγ (Finsupp.mem_support_iff.mpr h)
      · rw [ite_eq_right hcond]
    have he_max {a : K} {d : D} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
        (e[p, LaurentSeries ℂ, (d, m₁)] * e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] :
          𝒮(p, e, LaurentSeries ℂ)) = e[p, LaurentSeries ℂ, (d, m₁ + Finsupp.single a 1)] := by
      show NovikovSeries.single d (SuperMvPowerSeries.monomial p _ m₁ 1) *
        NovikovSeries.single 0 (SuperMvPowerSeries.monomial p _ (Finsupp.single a 1) 1) = _
      rw [NovikovSeries.single_mul_single, add_zero, SuperMvPowerSeries.monomial_mul_monomial,
        hkos_max hsupp, pow_zero, one_smul,
        show (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ) ^ oddDegree p m₁) = AlgHom.id _ _ from one_pow _,
        AlgHom.id_apply, mul_one]
    have hmonX {a : K} {m₁ : K →₀ ℕ} (hsupp : ∀ b ∈ m₁.support, b ≤ a) :
        (SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
          (m₁ + Finsupp.single a 1) 1) =
        SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) m₁ 1 *
          SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
            (Finsupp.single a 1) 1 := by
      rw [SuperMvPowerSeries.monomial_mul_monomial, hkos_max hsupp, pow_zero, one_smul,
        show (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ) ^ oddDegree p m₁) = AlgHom.id _ _ from one_pow _,
        AlgHom.id_apply, mul_one]
    have hWFB (b : K) : ∀ d n, ((Wlin (F b)).coeff d).coeff n ≠ 0 →
        (oddDegree p n : ZMod 2) = p b := by
      intro d n h
      change ((Dμ (F b)).coeff d).coeff n ≠ 0 at h
      rw [hDμ_coeff] at h
      exact hFpar b d n fun hc => h (by simp [hc])
    have hτ (b a : K) : (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) =
        (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) := by
      rcases hz2 (p a) with ha | ha <;> rcases hz2 (p b) with hb | hb <;> simp [ha, hb]
    have hSF (b a : K) : F a * Wlin (F b) =
        (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) • (Wlin (F b) * F a) := by
      have h := novikovSuper_supercommute hpos hfin (hFpar a) (hWFB b)
      rwa [hτ] at h
    -- First prove `σ (novikovTwist g) = novikovTwist (σ g)` via `novikovSuper_linearMap_ext`.
    let σL : 𝒮(p, e, LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p, e, LaurentSeries ℂ) :=
      { toFun := σ, map_add' := fun x y => map_add σ x y, map_smul' := hσsmul' }
    let twL : 𝒮(p, e, LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p, e, LaurentSeries ℂ) :=
      { toFun := novikovTwist, map_add' := map_add _, map_smul' := novikovTwist_smul }
    let Sσ : D → (K →₀ ℕ) → Finset (D × (K →₀ ℕ)) := fun d n => (hfd' d n).choose
    have hSσ : ∀ d n f f', (∀ t ∈ Sσ d n, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
        ((σ f).coeff d).coeff n = ((σ f').coeff d).coeff n :=
      fun d n => (hfd' d n).choose_spec
    have hσ_tw : ∀ g, σ (novikovTwist g) = novikovTwist (σ g) := by
      have hEq : σL.comp twL = twL.comp σL := by
        refine novikovSuper_linearMap_ext ?_ ?_ ?_
        · intro d n
          refine ⟨Sσ d n, fun f f' hEq => ?_⟩
          apply hSσ d n
          intro t ht
          show ((novikovTwist f).coeff t.1).coeff t.2 = ((novikovTwist f').coeff t.1).coeff t.2
          rw [novikovTwist_coeff, novikovTwist_coeff, hEq t ht]
        · intro d n
          refine ⟨Sσ d n, fun f f' hEq => ?_⟩
          show ((novikovTwist (σ f)).coeff d).coeff n = ((novikovTwist (σ f')).coeff d).coeff n
          rw [novikovTwist_coeff, novikovTwist_coeff, hSσ d n f f' hEq]
        · intro t
          show σ (novikovTwist e[p, LaurentSeries ℂ, t]) =
            novikovTwist (σ e[p, LaurentSeries ℂ, t])
          have htw_mon : novikovTwist e[p, LaurentSeries ℂ, t] =
              ((-1 : ℤˣ) ^ oddDegree p t.2) • e[p, LaurentSeries ℂ, t] := by
            refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
            rw [novikovTwist_coeff]
            by_cases hdm : d = t.1 ∧ m = t.2
            · rcases hdm with ⟨rfl, rfl⟩
              rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p t.2) with hu | hu
              · rw [hu, one_smul, one_smul]
              · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
                  NovikovSeries.coeff_neg, SuperMvPowerSeries.coeff_neg]
            · have h0 : ((e[p, LaurentSeries ℂ, t] : 𝒮(p, e, LaurentSeries ℂ)).coeff d).coeff m = 0 := by
                by_cases hd : d = t.1
                · subst hd
                  have hm : m ≠ t.2 := fun h => hdm ⟨rfl, h⟩
                  rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_monomial_ne hm]
                · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero]
              rw [h0, smul_zero]
              rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p t.2) with hu | hu
              · rw [hu, one_smul, h0]
              · rw [hu, Units.neg_smul, one_smul, NovikovSeries.coeff_neg,
                  SuperMvPowerSeries.coeff_neg, h0, neg_zero]
          rw [htw_mon, hsnuσ, hσmon' t, map_mul]
          have htw_s : novikovTwist (A := LaurentSeries ℂ)
              (NovikovSeries.single t.1 1) = NovikovSeries.single t.1 1 := by
            refine (novikovTwist_of_parity (A := LaurentSeries ℂ) 0 _ (fun d m hm => ?_)).trans (by simp)
            by_cases hdm : d = t.1 ∧ m = 0
            · rw [hdm.2, map_zero]; rfl
            · exfalso; apply hm
              by_cases hd : d = t.1
              · subst hd
                have hm0 : m ≠ 0 := fun h => hdm ⟨rfl, h⟩
                rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_right hm0]
              · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero]
          rw [htw_s]
          have htw_F : ∀ i : K, novikovTwist (F i) = (if p i = 1 then (-1 : ℤˣ) else 1) • F i :=
            fun i => novikovTwist_of_parity (p i) (F i) (hFpar i)
          have hlist : ∀ L : List K,
              novikovTwist ((L.map fun i => F i ^ t.2 i).prod) =
                ((-1 : ℤˣ) ^ (L.map fun i => if p i = 1 then t.2 i else 0).sum) •
                  (L.map fun i => F i ^ t.2 i).prod := by
            intro L
            induction L with
            | nil => simp
            | cons a L ih =>
              simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_pow, htw_F a, ih]
              have hpow_u : ∀ (u : ℤˣ) (n : ℕ) (x : 𝒮(p, e, LaurentSeries ℂ)),
                  (u • x) ^ n = (u ^ n) • x ^ n := by
                intro u n x
                induction n with
                | zero => simp
                | succ n ihn => rw [pow_succ, pow_succ, pow_succ, ihn, habsU, habsU', smul_smul]
              rw [hpow_u, habsU, habsU', smul_smul, pow_add]
              congr 1
              by_cases hpa : p a = 1
              · simp [hpa]
              · simp [hpa]
          rw [hlist, habsU']
          congr 1
          have hsum : ((t.2.support.sort (· ≤ ·)).map fun i => if p i = 1 then t.2 i else 0).sum =
              oddDegree p t.2 := by
            rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, oddDegree_apply]
            rfl
          rw [hsum]
      intro g; exact congrArg (fun f => f g) hEq
    -- Now prove the right-derivative chain rule via `novikovSuper_linearMap_ext`.
    let Φ : 𝒮(p, e, LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p, e, LaurentSeries ℂ) := Wlin.comp σL
    let Ψ : 𝒮(p, e, LaurentSeries ℂ) →ₗ[LaurentSeries ℂ] 𝒮(p, e, LaurentSeries ℂ) :=
      { toFun := fun h => σ (Wlin h) + ∑ a, σ (novikovRightDeriv a h) * Wlin (F a)
        map_add' := fun h₁ h₂ => by
          rw [map_add Wlin, map_add σ]
          have h1 : ∀ a, σ (novikovRightDeriv a (h₁ + h₂)) * Wlin (F a) =
              σ (novikovRightDeriv a h₁) * Wlin (F a) +
                σ (novikovRightDeriv a h₂) * Wlin (F a) := fun a => by
            rw [map_add (novikovRightDeriv a), map_add σ, add_mul]
          rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib, add_add_add_comm]
        map_smul' := fun c h => by
          rw [map_smul Wlin, hσsmul' c]
          have h2 : ∀ a, σ (novikovRightDeriv a (c • h)) * Wlin (F a) =
              c • (σ (novikovRightDeriv a h) * Wlin (F a)) := fun a => by
            rw [map_smul (novikovRightDeriv a), hσsmul' c, habsL]
          rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.smul_sum]
          change _ = c • _
          rw [smul_add] }
    have hΦ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, LaurentSeries ℂ),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((Φ f).coeff d).coeff n = ((Φ f').coeff d).coeff n := fun d n =>
      ⟨Sσ d n, fun f f' hEq => by
        show ((Dμ (σ f)).coeff d).coeff n = ((Dμ (σ f')).coeff d).coeff n
        rw [hDμ_coeff, hDμ_coeff, hSσ d n f f' hEq]⟩
    have hΨ : ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ f f' : 𝒮(p, e, LaurentSeries ℂ),
        (∀ t ∈ s, (f.coeff t.1).coeff t.2 = (f'.coeff t.1).coeff t.2) →
          ((Ψ f).coeff d).coeff n = ((Ψ f').coeff d).coeff n := by
      intro d n
      let sProd : K → Finset (D × (K →₀ ℕ)) := fun a =>
        ((novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose).biUnion
          fun u => (Sσ u.1 u.2).image fun t => (t.1, t.2 + Finsupp.single a 1)
      refine ⟨Sσ d n ∪ Finset.univ.biUnion sProd, fun f f' hEq => ?_⟩
      have h1 : ((σ (Wlin f)).coeff d).coeff n = ((σ (Wlin f')).coeff d).coeff n := by
        apply hSσ d n
        intro t ht
        show ((Dμ f).coeff t.1).coeff t.2 = ((Dμ f').coeff t.1).coeff t.2
        rw [hDμ_coeff, hDμ_coeff, hEq t (Finset.mem_union_left _ ht)]
      have h2 : ∀ a : K, ((σ (novikovRightDeriv a f) * Wlin (F a)).coeff d).coeff n =
          ((σ (novikovRightDeriv a f') * Wlin (F a)).coeff d).coeff n := by
        intro a
        have huu : ∀ u ∈ (novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose,
            ((σ (novikovRightDeriv a f)).coeff u.1).coeff u.2 =
              ((σ (novikovRightDeriv a f')).coeff u.1).coeff u.2 := by
          intro u hu
          apply hSσ u.1 u.2
          intro v hv
          have hv' : (v.1, v.2 + Finsupp.single a 1) ∈ Sσ d n ∪ Finset.univ.biUnion sProd :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a,
              Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩⟩)
          show (SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (f.coeff v.1)).coeff v.2 =
            (SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (f'.coeff v.1)).coeff v.2
          rw [SuperMvPowerSeries.coeff_pderiv, SuperMvPowerSeries.coeff_pderiv, hEq _ hv']
        exact ((novikovSuper_mul_finitelyDetermined hpos hfin (Wlin (F a)) d n).choose_spec
          (σ (novikovRightDeriv a f)) (σ (novikovRightDeriv a f')) huu).2
      show ((σ (Wlin f) + ∑ a, σ (novikovRightDeriv a f) * Wlin (F a)).coeff d).coeff n =
        ((σ (Wlin f') + ∑ a, σ (novikovRightDeriv a f') * Wlin (F a)).coeff d).coeff n
      rw [NovikovSeries.coeff_add, NovikovSeries.coeff_add,
        SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        NovikovSeries.coeff_sum, NovikovSeries.coeff_sum,
        superCoeff_sum, superCoeff_sum, h1]
      congr 1; exact Finset.sum_congr rfl fun a _ => h2 a
    have hmono : ∀ t : D × (K →₀ ℕ), Φ e[p, LaurentSeries ℂ, t] = Ψ e[p, LaurentSeries ℂ, t] := by
      suffices H : ∀ (n : ℕ) (t : D × (K →₀ ℕ)), Finsupp.degree t.2 = n →
          Φ e[p, LaurentSeries ℂ, t] = Ψ e[p, LaurentSeries ℂ, t] from fun t => H _ t rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro t ht
        rcases eq_or_ne t.2 0 with hm | hm
        · have he0 : e[p, LaurentSeries ℂ, t] =
              (NovikovSeries.single t.1 1 : 𝒮(p, e, LaurentSeries ℂ)) := by
            show NovikovSeries.single t.1 (SuperMvPowerSeries.monomial p _ t.2 1) = _
            rw [hm, ← SuperMvPowerSeries.one_def]
          have hΦ0 : Φ e[p, LaurentSeries ℂ, t] = eL t.1 • NovikovSeries.single t.1 1 := by
            show Wlin (σ e[p, LaurentSeries ℂ, t]) = _
            rw [he0, hσbase t.1, hWlin_single]
          have hΨ0 : Ψ e[p, LaurentSeries ℂ, t] = eL t.1 • NovikovSeries.single t.1 1 := by
            show σ (Wlin e[p, LaurentSeries ℂ, t]) +
                ∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, t]) * Wlin (F b) = _
            have hz : ∀ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, t]) = 0 := fun b => by
              rw [hDLb_single]
              show σ (NovikovSeries.single t.1 (SuperMvPowerSeries.pderiv p _ b
                (SuperMvPowerSeries.monomial p _ t.2 1))) = 0
              rw [SuperMvPowerSeries.pderiv_monomial_of_eq_zero (by rw [hm]; exact Finsupp.zero_apply),
                NovikovSeries.single_zero, map_zero]
            rw [Finset.sum_congr rfl (fun b _ => by rw [hz b, zero_mul]),
              Finset.sum_const_zero, add_zero, he0, hWlin_single, hσsmul', hσbase]
          rw [hΦ0, hΨ0]
        · have hne : t.2.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
          let a := t.2.support.max' hne
          have ha : a ∈ t.2.support := Finset.max'_mem _ _
          have ha0 : t.2 a ≠ 0 := Finsupp.mem_support_iff.mp ha
          let m₁ := t.2 - Finsupp.single a 1
          have hdecomp : t.2 = m₁ + Finsupp.single a 1 := (Finsupp.sub_add_single_one_cancel ha0).symm
          have hdeg : Finsupp.degree m₁ < n := by
            have h1 : n = Finsupp.degree m₁ + 1 := by
              rw [← ht, hdecomp, map_add, Finsupp.degree_single a 1]
            omega
          have hsupp : ∀ b ∈ m₁.support, b ≤ a := fun b hb => by
            refine Finset.le_max' _ _ ?_
            rw [Finsupp.mem_support_iff] at hb ⊢
            intro hb0; apply hb
            rw [Finsupp.tsub_apply, Finsupp.single_apply, hb0]
            by_cases hba : a = b <;> simp [hba]
          have he_split : (e[p, LaurentSeries ℂ, t] : 𝒮(p, e, LaurentSeries ℂ)) =
              e[p, LaurentSeries ℂ, (t.1, m₁)] * e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] := by
            show NovikovSeries.single t.1 (SuperMvPowerSeries.monomial p _ t.2 1) = _
            rw [hdecomp]; exact (he_max hsupp).symm
          have hp : SuperMvPowerSeries.monomial p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) t.2 1 =
              SuperMvPowerSeries.monomial p _ m₁ 1 * SuperMvPowerSeries.X p _ a := by
            rw [hdecomp, hmonX hsupp, ← SuperMvPowerSeries.X_def]
          have hd2 (b : K) : novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)] *
                e[p, LaurentSeries ℂ, (0, Finsupp.single a 1)] =
              NovikovSeries.single t.1
                (SuperMvPowerSeries.pderiv p _ b (SuperMvPowerSeries.monomial p _ m₁ 1) *
                  SuperMvPowerSeries.X p _ a) := by
            rw [hDLb_single b t.1 _, NovikovSeries.single_mul_single, add_zero,
              ← SuperMvPowerSeries.X_def]
          have hDLbt (b : K) : σ (novikovRightDeriv b e[p, LaurentSeries ℂ, t]) =
              (if b = a then σ e[p, LaurentSeries ℂ, (t.1, m₁)] else 0) +
                (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
                  (σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * F a) := by
            rw [hDLb_single b t.1 _, hp, hpderiv_mul_X b a _, NovikovSeries.single_add,
              hsingle_if t.1 b a _, map_add σ]
            by_cases hba : b = a
            · rw [ite_eq_left hba, ite_eq_left hba, hsnu, hsnuσ, ← hd2 b, map_mul σ, hσXf a]
            · rw [ite_eq_right hba, ite_eq_right hba, map_zero, hsnu, hsnuσ, ← hd2 b, map_mul σ, hσXf a]
          have hstep (b : K) : (if p b = 1 then (if p a = 1 then (-1 : ℤˣ) else 1) else 1) •
              ((σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * F a) * Wlin (F b)) =
                (σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
            rw [mul_assoc, hSF b a, habsU', smul_smul, htau b a, one_smul, mul_assoc]
          have hMul (b : K) : σ (novikovRightDeriv b e[p, LaurentSeries ℂ, t]) * Wlin (F b) =
              (if b = a then σ e[p, LaurentSeries ℂ, (t.1, m₁)] else 0) * Wlin (F b) +
                (σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
            rw [hDLbt b, add_mul, habsU, hstep b]
          have hSum : ∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, t]) * Wlin (F b) =
              σ e[p, LaurentSeries ℂ, (t.1, m₁)] * Wlin (F a) +
                (∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
            rw [Finset.sum_congr rfl (fun b _ => hMul b), Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
                (fun b _ hba => by rw [ite_eq_right hba, zero_mul]), ite_eq_left rfl]
            · rw [← Finset.sum_mul]
          have hlin : Wlin (σ e[p, LaurentSeries ℂ, (t.1, m₁)]) =
              eL t.1 • σ e[p, LaurentSeries ℂ, (t.1, m₁)] +
                ∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b) := by
            have heq := ih _ hdeg (t.1, m₁) rfl
            change Wlin (σ e[p, LaurentSeries ℂ, (t.1, m₁)]) =
              σ (Wlin e[p, LaurentSeries ℂ, (t.1, m₁)]) + _ at heq
            rw [heq, hWlin_single, hσsmul']
          have hσsplit : σ e[p, LaurentSeries ℂ, t] = σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F a := by
            rw [he_split, map_mul σ, hσXf a]
          have hΦm : Φ e[p, LaurentSeries ℂ, t] =
              σ e[p, LaurentSeries ℂ, (t.1, m₁)] * Wlin (F a) +
                (eL t.1 • σ e[p, LaurentSeries ℂ, (t.1, m₁)] +
                  ∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a := by
            show Dμ (σ e[p, LaurentSeries ℂ, t]) = _
            rw [hσsplit, eulerWeightOp_mul, add_comm]
            change σ e[p, LaurentSeries ℂ, (t.1, m₁)] * Wlin (F a) +
              Wlin (σ e[p, LaurentSeries ℂ, (t.1, m₁)]) * F a = _
            rw [hlin]
          have hΨm : Ψ e[p, LaurentSeries ℂ, t] =
              eL t.1 • (σ e[p, LaurentSeries ℂ, (t.1, m₁)] * F a) +
                (σ e[p, LaurentSeries ℂ, (t.1, m₁)] * Wlin (F a) +
                  (∑ b, σ (novikovRightDeriv b e[p, LaurentSeries ℂ, (t.1, m₁)]) * Wlin (F b)) * F a) := by
            show σ (Wlin e[p, LaurentSeries ℂ, t]) + _ = _
            rw [hWlin_single, hσsmul', hσsplit, hSum]
          rw [hΦm, hΨm, add_mul, habsL]; ac_rfl
    have hΦΨ : Φ = Ψ := novikovSuper_linearMap_ext hΦ hΨ hmono
    have hRight : ∀ g, Dμ (σ g) = σ (Dμ g) + ∑ a, σ (novikovRightDeriv a g) * Dμ (F a) :=
      fun g => congrArg (fun f => f g) hΦΨ
    refine ⟨hRight, fun g => ?_, hσ_tw⟩
    rw [hRight g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases hz2 (p a) with hpa | hpa
    · have hne : p a ≠ 1 := by rw [hpa]; decide
      have hDL : novikovLeftDerivOp a g = novikovRightDeriv a g := by
        simp [novikovLeftDerivOp, hne]
      rw [hDL]
      exact novikovSuper_comm_even _ (Dμ (F a)) (fun d m hm => by
        rw [← hpa]; exact hWFB a d m hm)
    · have hDL : novikovLeftDerivOp a g = novikovTwist (novikovRightDeriv a g) := by
        simp [novikovLeftDerivOp, hpa]
      rw [hDL, hσ_tw]
      exact novikovSuper_comm_odd _ (Dμ (F a)) (fun d m hm => by
        rw [← hpa]; exact hWFB a d m hm)
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  obtain ⟨hr, hq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hFpar
  obtain ⟨σ₀, hσ₀, hσ₀_smul, -⟩ := novikovSuperSubstitution_ringHom hpos hfin F hF0 hr hq
  have hloop_σ : ∀ g z, loopCoeffHom p e z (σ g) = σ₀ (loopCoeffHom p e z g) := fun g z =>
    ((isLoopBulkSubstitution_iff_loopCoeffHom p e F σ₀ hσ₀ g (σ g)).mp (hσ g) z).symm
  have hV_coeff : ∀ i d m, ((V i).coeff d).coeff m = embSCoeff (((F i).coeff d).coeff m) :=
    fun i d m => (novikovSuper_coeff_map p e embSCoeff).choose_spec.1 (F i) d m
  let Dμ₀ := eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ)
    (μ.comp (AddMonoidHom.fst D (K →₀ ℕ)))
  have hDV_emb : ∀ i d m, ((Dμ (V i)).coeff d).coeff m = embSCoeff (((Dμ₀ (F i)).coeff d).coeff m) := by
    intro i d m
    rw [eulerWeightOp_coeff, eulerWeightOp_coeff, hV_coeff]
    refine HahnSeries.ext (funext fun k => ?_)
    dsimp only [ι, embSCoeff]
    rw [RingHom.comp_apply, HahnSeries.coeff_mapRingHom, HahnSeries.C_mul_eq_smul,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, HahnSeries.coeff_mapRingHom, map_mul]
  have hDV_par : ∀ i d m, (((Dμ (V i)).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    rw [eulerWeightOp_coeff, hV_coeff] at hne
    exact hFpar i d m fun h0 => hne (by rw [h0, map_zero, mul_zero])
  -- Extracting the `z`-th loop coefficient of `Dμ (V a) * x` equals `Dμ₀ (F a) * loopCoeffHom z x`.
  have hloop_mul_DV : ∀ a (x : 𝒮(p, e, A∞)) (z : ℤ),
      loopCoeffHom p e z (Dμ (V a) * x) = Dμ₀ (F a) * loopCoeffHom p e z x := by
    intro a x z
    have hC_inj : Function.Injective (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ) := by
      intro c1 c2 h
      have h0 := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 0) h
      simpa using h0
    have hscalar : ∀ (Y : LaurentSeries ℂ) (X : A∞) (Xz : LaurentSeries ℂ) (k : ℤ),
        (∀ b : ℤ, Xz.coeff b = (X.coeff b).coeff z) →
        ((embSCoeff Y * X).coeff k).coeff z = (Y * Xz).coeff k := by
      intro Y X Xz k hXz
      have hYs : (embSCoeff Y).support ⊆ Y.support := by
        rw [HahnSeries.support_mapRingHom_of_injective Y hC_inj]
      have hXs : Xz.support ⊆ X.support := by
        intro b hb
        have hne : Xz.coeff b ≠ 0 := by simpa using hb
        rw [hXz b] at hne
        by_contra hnot
        have h0 : X.coeff b = 0 := by by_contra h; exact hnot (by simpa using h)
        rw [h0] at hne; simp at hne
      rw [HahnSeries.coeff_mul_left' Y.isPWO_support hYs,
        HahnSeries.coeff_mul_right' X.isPWO_support hXs]
      let lpCoeff : LaurentPolynomial ℂ →+ ℂ :=
        { toFun := fun f => f.coeff z
          map_zero' := by simp
          map_add' := fun f g => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
      change lpCoeff (∑ ij ∈ Finset.antidiagonal Y.isPWO_support X.isPWO_support k,
        (embSCoeff Y).coeff ij.1 * X.coeff ij.2) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      change ((embSCoeff Y).coeff ij.1 * X.coeff ij.2).coeff z = Y.coeff ij.1 * Xz.coeff ij.2
      dsimp only [embSCoeff]
      rw [HahnSeries.coeff_mapRingHom, LaurentPolynomial.coeff_C_mul, hXz ij.2]
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun m hm =>
      HahnSeries.ext (funext fun k => ?_)
    let s := (finite_add_eq_of_energy hpos hfin d).toFinset
    have hs : ∀ q : D × D, q ∈ s ↔ q.1 + q.2 = d := fun _ => Set.Finite.mem_toFinset _
    rw [loopCoeffHom_coeff, novikovSuper_coeff_mul (Dμ (V a)) x d s hs hm,
      novikovSuper_coeff_mul (Dμ₀ (F a)) (loopCoeffHom p e z x) d s hs hm]
    let hahnLoopHom : A∞ →+ ℂ :=
      { toFun := fun f => (f.coeff k).coeff z
        map_zero' := by simp
        map_add' := fun f g => by rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
    let hahnCoeff : LaurentSeries ℂ →+ ℂ :=
      { toFun := fun f => f.coeff k
        map_zero' := HahnSeries.coeff_zero
        map_add' := fun f g => HahnSeries.coeff_add }
    change hahnLoopHom (∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m, _) =
      hahnCoeff (∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m, _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with hu | hu
    · rw [hu, one_smul, one_smul]
      show ((((Dμ (V a)).coeff q.1).coeff r.1 * (x.coeff q.2).coeff r.2).coeff k).coeff z =
        (((Dμ₀ (F a)).coeff q.1).coeff r.1 * ((loopCoeffHom p e z x).coeff q.2).coeff r.2).coeff k
      rw [hDV_emb a q.1 r.1]
      exact hscalar _ _ _ k (fun b => loopCoeffHom_coeff p e z x q.2 r.2 b)
    · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, map_neg]
      congr 1
      show ((((Dμ (V a)).coeff q.1).coeff r.1 * (x.coeff q.2).coeff r.2).coeff k).coeff z =
        (((Dμ₀ (F a)).coeff q.1).coeff r.1 * ((loopCoeffHom p e z x).coeff q.2).coeff r.2).coeff k
      rw [hDV_emb a q.1 r.1]
      exact hscalar _ _ _ k (fun b => loopCoeffHom_coeff p e z x q.2 r.2 b)
  -- `loopCoeffHom z` commutes with `novikovTwist` and `novikovLeftDerivOp`.
  have hloop_tw : ∀ g z, loopCoeffHom p e z (novikovTwist g) =
      novikovTwist (loopCoeffHom p e z g) := fun g z => by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
      HahnSeries.ext (funext fun k => ?_))
    rw [loopCoeffHom_coeff, novikovTwist_coeff, novikovTwist_coeff]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p m) with hu | hu
    · rw [hu, one_smul, one_smul, loopCoeffHom_coeff]
    · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul, HahnSeries.coeff_neg,
        HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, loopCoeffHom_coeff]
  have hloop_DL : ∀ a g z, loopCoeffHom p e z (novikovLeftDerivOp a g) =
      novikovLeftDerivOp a (loopCoeffHom p e z g) := by
    intro a g z
    have hloop_DR : loopCoeffHom p e z (novikovRightDeriv a g) =
        novikovRightDeriv a (loopCoeffHom p e z g) := by
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
        HahnSeries.ext (funext fun k => ?_))
      rw [loopCoeffHom_coeff]
      show ((((SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (g.coeff d)).coeff m).coeff k).coeff z) =
        ((SuperMvPowerSeries.pderiv p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) a
          ((loopCoeffHom p e z g).coeff d)).coeff m).coeff k
      rw [SuperMvPowerSeries.coeff_pderiv, SuperMvPowerSeries.coeff_pderiv]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p m (Finsupp.single a 1)) with hu | hu
      · rw [hu, one_smul, one_smul, ← Nat.cast_add_one, ← Nat.cast_add_one,
          ← nsmul_eq_mul, ← nsmul_eq_mul, HahnSeries.coeff_nsmul, HahnSeries.coeff_nsmul,
          Pi.smul_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_smul_apply, loopCoeffHom_coeff]
      · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
          ← Nat.cast_add_one, ← Nat.cast_add_one, ← nsmul_eq_mul, ← nsmul_eq_mul,
          smul_neg, smul_neg, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
          HahnSeries.coeff_nsmul, HahnSeries.coeff_nsmul,
          Pi.smul_apply, Pi.smul_apply,
          AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_smul_apply,
          loopCoeffHom_coeff]
    by_cases hpa : p a = 1
    · simp only [novikovLeftDerivOp, LinearMap.coe_mk, AddHom.coe_mk, hpa, ↓reduceIte]
      rw [hloop_tw, hloop_DR]
    · simp only [novikovLeftDerivOp, LinearMap.coe_mk, AddHom.coe_mk, hpa, ↓reduceIte]
      exact hloop_DR
  -- `σ` is `A∞`-linear!
  have hσ_smul : ∀ (c : A∞) (g : 𝒮(p, e, A∞)), σ (c • g) = c • σ g := by
    intro c g
    refine loopCoeffHom_ext p e fun z => ?_
    -- Write `c` as a finite sum of `z`-slices? No, `c • g` is entrywise multiplication by `c` in `A∞`!
    -- Even better: `loopCoeffHom z (c • g)` on `(d, m)` is `∑_{z1+z2=z} (c_{z1} • loopCoeffHom z2 g)`!
    -- Use `HahnSeries` / `LaurentPolynomial` multiplication at `(d, m, k, z)`.
    -- Wait: check how `c` interacts with `σ`: `c • g = single 0 (C c) * g`!
    have hsmul_mul : ∀ (c0 : A∞) (x : 𝒮(p, e, A∞)),
        c0 • x = NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) c0) * x := fun c0 x => by
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun m hm => ?_
      let s := (finite_add_eq_of_energy hpos hfin d).toFinset
      have hs : ∀ q : D × D, q ∈ s ↔ q.1 + q.2 = d := fun _ => Set.Finite.mem_toFinset _
      rw [novikovSuper_coeff_mul _ x d s hs hm,
        Finset.sum_eq_single_of_mem (0, d) ((hs _).mpr (zero_add d)) (fun q _ hq => by
          have hq1 : q.1 ≠ 0 := fun h0 => hq (Prod.ext h0 (by have := (hs q).mp ‹_›; rw [h0, zero_add] at this; exact this))
          refine Finset.sum_eq_zero fun r _ => by
            rw [NovikovSeries.coeff_single_of_ne hq1, SuperMvPowerSeries.coeff_zero, zero_mul, smul_zero]),
        Finset.sum_eq_single_of_mem (0, m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))
          (fun r hr hr0 => by
            have hr1 : r.1 ≠ 0 := fun h0 => hr0 (Prod.ext h0 (by
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hr; rw [h0, zero_add] at this; exact this))
            rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C,
              ite_eq_right hr1, zero_mul, smul_zero])]
      dsimp only
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C, ite_eq_left rfl,
        map_zero, AddMonoidHom.zero_apply, pow_zero, one_smul,
        NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
    have hσ_const : σ (NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) c)) =
        NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) c) := by
      refine loopCoeffHom_ext p e fun z' => ?_
      rw [hloop_σ]
      let cz : LaurentSeries ℂ :=
        { coeff := fun k => (c.coeff k).coeff z'
          isPWO_support' := c.isPWO_support.mono fun k hk => by
            have hne : (c.coeff k).coeff z' ≠ 0 := by simpa using hk
            by_contra hnot
            have h0 : c.coeff k = 0 := by by_contra h; exact hnot (by simpa using h)
            rw [h0] at hne; simp at hne }
      have hlc : loopCoeffHom p e z' (NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) c)) =
          cz • (1 : 𝒮(p, e, LaurentSeries ℂ)) := by
        refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
          HahnSeries.ext (funext fun k => ?_))
        rw [loopCoeffHom_coeff, NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
        by_cases hdm : d = 0 ∧ m = 0
        · rcases hdm with ⟨rfl, rfl⟩
          rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C, ite_eq_left rfl,
            NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one, ite_eq_left rfl,
            smul_eq_mul, mul_one]
        · by_cases hd : d = 0
          · subst hd
            have hm0 : m ≠ 0 := fun h => hdm ⟨rfl, h⟩
            rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C, ite_eq_right hm0,
              NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
              ite_eq_right hm0, smul_zero, HahnSeries.coeff_zero,
              AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, HahnSeries.coeff_zero]
          · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
              NovikovSeries.coeff_one, ite_eq_right hd, SuperMvPowerSeries.coeff_zero, smul_zero,
              HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
              HahnSeries.coeff_zero]
      rw [hlc, hσ₀_smul, map_one]
    rw [hsmul_mul c g, map_mul, hσ_const, ← hsmul_mul c (σ g)]
  have hDL_eq : ∀ a x, DL a x = novikovLeftDerivOp a x := fun a x =>
    NovikovSeries.ext fun d => by
      dsimp only [DL, novikovLeftDerivOp, novikovTwist, novikovRightDeriv, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> rfl
  have htw_eq : ∀ x, tw x = novikovTwist x := fun _ => rfl
  obtain ⟨-, hLeft₀, hTw₀⟩ := hnov σ₀ hσ₀
  refine ⟨hV_coeff, hDV_par, hσ_smul, fun g => ?_, fun g => ?_⟩
  · refine loopCoeffHom_ext p e fun z => ?_
    rw [htw_eq, htw_eq, hloop_σ, hloop_tw, hloop_tw, hloop_σ, hTw₀]
  · refine loopCoeffHom_ext p e fun z => ?_
    rw [loopEulerWeight_coeff, hloop_σ, map_add, map_sum, hloop_σ, loopEulerWeight_coeff]
    rw [Finset.sum_congr rfl fun a _ => by rw [hDL_eq, hloop_mul_DV, hloop_σ, hloop_DL]]
    exact hLeft₀ (loopCoeffHom p e z g)


end HodgeAtoms
