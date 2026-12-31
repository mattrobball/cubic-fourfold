module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.unlocalize.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

/-- Clear a finite localization formula simultaneously on the components and the
ambient stack. The denominator also kills the possible torsion in the difference. -/
theorem bigJFixed_clear {C : Type*} [Fintype C]
    (X : AffineEquivariantDMStack k r) (F : C → AffineEquivariantDMStack k r)
    (i : ∀ c, (F c).action.action ⟶ X.action.action)
    (hi : ∀ c, IsProperMorphismDMStacks (F c).isDM X.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        (F c).stack (F c).action X.stack X.action (i c)))
    (v : CH X) (x : ∀ c, LocalizedEquivariantChow (F c))
    (h : LocalizedEquivariantChow.tmul X 1 v =
      ∑ c, localizedEquivariantChowPushforward (F c) X (i c) (hi c) (x c)) :
    ∃ (s : (equivariantChowDenominators.{u} r)) (y : ∀ c, CH (F c)),
      (∀ c, (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) s.val • x c = LocalizedEquivariantChow.tmul (F c) 1 (y c)) ∧
      equivariantOpCap X (equivariantChowCoefficientMap X s.val) v =
        ∑ c, equivariantChowTotalMap (F c) X id
          (equivariantChowPushforward (F c) X (i c) (hi c)) (y c) := by
  classical
  let cap (Z : AffineEquivariantDMStack k r) := (equivariantOpCap Z).comp (equivariantChowCoefficientMap Z)
  let inc (Z : AffineEquivariantDMStack k r) : CH Z →+ LocalizedEquivariantChow Z :=
    ⟨⟨LocalizedEquivariantChow.tmul Z 1, LocalizedEquivariantChow.tmul_zero Z 1⟩,
      LocalizedEquivariantChow.tmul_add Z 1⟩
  have scale (Z : AffineEquivariantDMStack k r) (a : EquivariantChowCoefficients.{u} r)
      (w : CH Z) : (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) a • inc Z w = inc Z (cap Z a w) := by
    exact (LocalizedEquivariantChow.smul_tmul Z ((algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) a) 1 w).trans
      (LocalizedEquivariantChow.tmul_algebraMap Z a 1 w)
  have liftOne (Z : AffineEquivariantDMStack k r) (z : LocalizedEquivariantChow Z) :
      ∃ (s : (equivariantChowDenominators.{u} r)) (w : CH Z), (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) s.val • z = inc Z w := by
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul a w =>
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (equivariantChowDenominators.{u} r) a
      change a * (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) s.val = (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) b at hs
      refine ⟨s, cap Z b w, ?_⟩
      rw [LocalizedEquivariantChow.smul_tmul, mul_comm, hs, ← scale,
        show inc Z w = LocalizedEquivariantChow.tmul Z 1 w from rfl,
        LocalizedEquivariantChow.smul_tmul, mul_one]
    | add a b ha hb =>
      obtain ⟨s, w, hw⟩ := ha
      obtain ⟨t, u, hu⟩ := hb
      refine ⟨t * s, cap Z t.val w + cap Z s.val u, ?_⟩
      rw [Submonoid.coe_mul, map_mul, smul_add, mul_smul, hw, scale,
        mul_comm, mul_smul, hu, scale, map_add]
  choose s w hw using fun c => liftOne (F c) (x c)
  let d : (equivariantChowDenominators.{u} r) := ∏ c, s c
  let t (c : C) : (equivariantChowDenominators.{u} r) := ∏ j ∈ Finset.univ.erase c, s j
  let y (c : C) := cap (F c) (t c).val (w c)
  have hy (c : C) : (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))) d.val • x c = inc (F c) (y c) := by
    rw [show d = t c * s c from (Finset.prod_erase_mul _ s (Finset.mem_univ c)).symm,
      Submonoid.coe_mul, map_mul, mul_smul, hw, scale]
  let p (c : C) := equivariantChowTotalMap (F c) X id
    (equivariantChowPushforward (F c) X (i c) (hi c))
  have hz : inc X (cap X d.val v - ∑ c, p c (y c)) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero, ← scale,
      show inc X v = LocalizedEquivariantChow.tmul X 1 v from rfl, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← map_smul, hy]
    exact localizedEquivariantChowPushforward_tmul (F c) X (i c) (hi c) 1 (y c)
  obtain ⟨a, ha⟩ := (localizedEquivariantChow_tmul_one_eq_zero_iff_general X _).mp hz
  refine ⟨a * d, fun c => cap (F c) a.val (y c), fun c => ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, mul_smul, hy, scale]
    rfl
  · change cap X (a * d).val v = ∑ c, p c (cap (F c) a.val (y c))
    rw [Submonoid.coe_mul, map_mul, mul_apply_eq_comp]
    rw [map_sub, sub_eq_zero, map_sum] at ha
    refine ha.trans (Finset.sum_congr rfl fun c _ => ?_)
    change _ = p c (equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) a.val) (y c))
    rw [← equivariantChowCoefficientMap_pullback (F c) X (i c) a.val]
    exact equivariantChowProperCap (F c) X (i c) (hi c) (equivariantChowCoefficientMap X a.val) (y c)

end HodgeAtoms
