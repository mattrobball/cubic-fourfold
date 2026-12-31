module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.tame_symbol_vanishing
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.proper_projection
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Topology
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

universe u

/-- Choose stalk units representing a rational function on the branches where it has
order zero. The other entries of the family are unused. -/
theorem exists_branchUnits_of_ord_zero {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [IsLocallyNoetherian X] [IsNormalScheme X] (f : X.functionFieldˣ)
    (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1) :
    ∃ u : ∀ y : S, (X.presheaf.stalk y.1)ˣ, ∀ y : S,
      X.ord (f : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f := by
  classical
  refine Classical.axiomOfChoice (α := ↥S) (β := fun y => (X.presheaf.stalk y.1)ˣ)
    (r := fun y x => X.ord (f : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField x.val = f) ?_
  intro y
  by_cases h : X.ord (f : X.functionField) y.1 = 0
  · have hd : IsDiscreteValuationRing (X.presheaf.stalk y.1) :=
      IsNormalScheme.isDiscreteValuationRing_stalk y.1 (hS _ y.2)
    rw [HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac
      y.1 (hS _ y.2) _ f.ne_zero] at h
    have hm : (f : X.functionField) ∈ MonoidHom.mker
        (Ring.ordFrac (X.presheaf.stalk y.1) (K := X.functionField)) := by
      rw [MonoidHom.mem_mker]
      have hne : Ring.ordFrac (X.presheaf.stalk y.1) (f : X.functionField) ≠ 0 :=
        (f.isUnit.map (Ring.ordFrac (X.presheaf.stalk y.1) (K := X.functionField))).ne_zero
      exact (WithZero.exp_log hne).symm.trans
        ((congrArg WithZero.exp h).trans WithZero.exp_zero)
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hm
    obtain ⟨a, ha, he⟩ := hm
    change IsUnit a at ha
    exact ⟨ha.unit, fun _ => (congrArg (algebraMap (X.presheaf.stalk y.1) X.functionField) ha.unit_spec).trans he⟩
  · exact ⟨1, fun h0 => (h h0).elim⟩

/-- At a codimension-two point, the difference of the two successive divisor
intersections away from shared components is the boundary of Kresch's functions
on the shared components. -/
theorem kresch_boundary_coefficient (k : Type u) [Field k] {X : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (z : X) (hz : Order.coheight z = 2) (f g : X.functionFieldˣ)
    (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
    (hsupp : ∀ y : X, y ⤳ z →
      (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
    (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
    (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
    (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
      algebraMap (X.presheaf.stalk y.1) X.functionField (v y).val = g) :
    let a := fun y : S => X.ord (f : X.functionField) y.1
    let b := fun y : S => X.ord (g : X.functionField) y.1
    let res := fun y : S => Units.map
      ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
    let D := fun (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) z
    (∑ y : S, if a y = 0 then b y * D y (res y (u y)) else 0) -
      (∑ y : S, if b y = 0 then a y * D y (res y (v y)) else 0) =
      ∑ y : S, if a y ≠ 0 ∧ b y ≠ 0 then
        D y (tameResidue X y.1 (hS _ y.2) f g) else 0 := by
  intro a b res D
  let t := fun y : S => tameResidue X y.1 (hS _ y.2) f g
  have hzero : (∑ y : S, D y (t y)) = 0 :=
    finset_sum_tameResidue_eq_zero k z hz f g S hS hsupp
  have hterm : ∀ y : S,
      (if a y = 0 then b y * D y (res y (u y)) else 0) -
      (if b y = 0 then a y * D y (res y (v y)) else 0) =
      (if a y ≠ 0 ∧ b y ≠ 0 then D y (t y) else 0) - D y (t y) := by
    intro y
    have hd : IsDiscreteValuationRing (X.presheaf.stalk y.1) :=
      IsNormalScheme.isDiscreteValuationRing_stalk y.1 (hS _ y.2)
    have hn : IsLocallyNoetherian (cycleComponent X y.1) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
    have ha : WithZero.log (Ring.ordFrac (X.presheaf.stalk y.1) (f : X.functionField)) = a y :=
      (HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y.1 (hS _ y.2) _ f.ne_zero).symm
    have hb : WithZero.log (Ring.ordFrac (X.presheaf.stalk y.1) (g : X.functionField)) = b y :=
      (HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y.1 (hS _ y.2) _ g.ne_zero).symm
    have hpow : ∀ (r : (X.presheaf.stalk y.1)ˣ) (n : ℤ),
        algebraMap (X.presheaf.stalk y.1) X.functionField (r ^ n).val =
          (algebraMap (X.presheaf.stalk y.1) X.functionField r.val) ^ n := by
      intro r n
      exact (congrArg Units.val
        (map_zpow (Units.map (algebraMap (X.presheaf.stalk y.1) X.functionField).toMonoidHom)
          r n)).trans (Units.val_zpow_eq_zpow_val _ _)
    have hD : ∀ (r : (X.presheaf.stalk y.1)ˣ) (n : ℤ),
        D y (res y (r ^ n)) = n * D y (res y r) := by
      intro r n
      rw [map_zpow]
      exact map_div_zpow_apply (cycleComponentι X y.1) (res y r) n z
    by_cases hfa : a y = 0
    · have ht : t y = res y (u y ^ (-b y)) := by
        apply tameResidue_eq_of_eq
        rw [ha, hb, hfa, zpow_zero, one_div, hpow, hu y hfa, zpow_neg]
      rw [ht, hD]
      simp [hfa]
    · by_cases hgb : b y = 0
      · have ht : t y = res y (v y ^ a y) := by
          apply tameResidue_eq_of_eq
          rw [ha, hb, hgb, zpow_zero, div_one, hpow, hv y hgb]
        rw [ht, hD]
        simp [hfa, hgb]
      · simp [hfa, hgb]
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun y _ => hterm y),
    Finset.sum_sub_distrib, hzero, sub_zero]

end HodgeAtoms
