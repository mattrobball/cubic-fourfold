module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.point_value
public section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- For a normalized slice restriction, the ring section pulled back at a point over `W`
which corresponds to the identity of `W.left` is the section itself. -/
theorem markedRestrictionScalar (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ)
    {W : Over U}
    (p : (r.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).obj.obj (op W))
    (hp : (e.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).hom.app (op W) p =
      (toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left))
    (c : R.obj.obj (op W.left)) :
    cotangentPulledBackRingSections r.geometric r.structureMap p c = c := by
  let M : SheafOfModules.{u + 1} (ringCatSheaf R) := SheafOfModules.unit (ringCatSheaf R)
  have hmapid : ∀ x : M.val.obj (op W.left), M.val.map (𝟙 (op W.left)) x = x := by
    intro x
    rw [PresheafOfModules.map_id]
    rfl
  have hc : (ρ.hom.app M).val.app (op W)
        (modulePullbackPointValue r M p (show M.val.obj (op W.left) from c)) =
      (show ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M).val.obj (op W) from c) := by
    have hpoint := isNormalizedSliceRestriction_pointValue R U r e ρ h M p (𝟙 W.left) hp
      (show M.val.obj (op W.left) from c)
    rw [op_id] at hpoint
    exact hpoint.trans (hmapid _)
  have h1 : (ρ.hom.app M).val.app (op W)
        (modulePullbackPointValue r M p (show M.val.obj (op W.left) from
          (1 : R.obj.obj (op W.left)))) =
      (show ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M).val.obj (op W) from
        (1 : R.obj.obj (op W.left))) := by
    have hpoint := isNormalizedSliceRestriction_pointValue R U r e ρ h M p (𝟙 W.left) hp
      (show M.val.obj (op W.left) from (1 : R.obj.obj (op W.left)))
    rw [op_id] at hpoint
    exact hpoint.trans (hmapid _)
  have hsmul1 : (show (ringCatSheaf R).obj.obj (op W.left) from c) •
        (show M.val.obj (op W.left) from (1 : R.obj.obj (op W.left))) =
      (show M.val.obj (op W.left) from c) := by
    show c * (1 : R.obj.obj (op W.left)) = c
    rw [mul_one]
  have hlin := (modulePullbackPointValue_linear r M p).2
    (show M.val.obj (op W.left) from c)
    (show M.val.obj (op W.left) from (1 : R.obj.obj (op W.left)))
  have key := congrArg ((ρ.hom.app M).val.app (op W)) hlin
  rw [hsmul1, map_smul, h1, hc] at key
  have hkeyR : (show (R.over U).obj.obj (op W) from c) =
      cotangentPulledBackRingSections r.geometric r.structureMap p c *
        (1 : (R.over U).obj.obj (op W)) := key
  rw [mul_one] at hkeyR
  exact hkeyR.symm

end HodgeAtoms.Stack
