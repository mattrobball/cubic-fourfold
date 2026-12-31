module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections

/-!
# The canonical identification of the module pullback to a slice, on sections, inverted
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- If an isomorphism of sheaves of modules sends a section `a` to `b`, its inverse sends `b` to `a`. -/
theorem sheafOfModules_iso_inv_app {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u + 1}} {M N : SheafOfModules.{u + 1} R} (i : M ≅ N) {W : C}
    {a : M.val.obj (op W)} {b : N.val.obj (op W)} (h : i.hom.val.app (op W) a = b) :
    i.inv.val.app (op W) b = a := by
  subst h
  exact congrArg (fun k => k.val.app (op W) a) i.hom_inv_id

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- For an identification of the inverse image to the slice over `U` with the restriction to `U`, the point
of the inverse image of an object `W` over `U` which corresponds to the identity of `W`. -/
def sliceIdentityPoint (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (W : Over U) :
    (r.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).obj.obj (op W) :=
  (e.inv.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).hom.app (op W)
    ((toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left))

/-- The point of the identity is sent to the section of the represented sheaf given by the identity. -/
theorem sliceIdentityPoint_spec (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (W : Over U) :
    (e.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left))).hom.app (op W)
        (sliceIdentityPoint R U r e W) =
      (toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left) :=
  ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (e.inv_hom_id_app
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W.left)))) (op W))
    ((toSheafify J (yoneda.obj W.left)).app (op W.left) (𝟙 W.left))

/-- The inverse of a normalized identification of the module pullback with the restriction sends a section
over `W` to the value of its pullback at the point of the identity of `W`. -/
theorem isNormalizedSliceRestriction_inv_app (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ) (M : SheafOfModules.{u + 1} (ringCatSheaf R))
    (W : Over U) (m : M.val.obj (op W.left)) :
    (ρ.inv.app M).val.app (op W) m = modulePullbackPointValue r M (sliceIdentityPoint R U r e W) m := by
  refine sheafOfModules_iso_inv_app (ρ.app M) ?_
  refine (isNormalizedSliceRestriction_pointValue R U r e ρ h M (sliceIdentityPoint R U r e W) (𝟙 W.left)
    (sliceIdentityPoint_spec R U r e W) m).trans ?_
  exact congrArg (fun k => k.hom m) (M.val.map_id (op W.left))

/-- When a normalized identification of the module pullback with the restriction exists, the pullback of
ring sections at the point of the identity is the identity. -/
theorem pulledBackRingSections_sliceIdentityPoint (R : Sheaf J CommRingCat.{u + 1}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (r : RingedToposMorphism R (R.over U)) (e : r.geometric.L ≅ J.overPullback (Type (u + 1)) U)
    (ρ : modulePullback R (R.over U) r ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (h : isNormalizedSliceRestriction R U r e ρ) (W : Over U) (c : (ringCatSheaf R).obj.obj (op W.left)) :
    cotangentPulledBackRingSections r.geometric r.structureMap (sliceIdentityPoint R U r e W) c = c := by
  let O := SheafOfModules.unit (ringCatSheaf R)
  let p := sliceIdentityPoint R U r e W
  let o : O.val.obj (op W.left) := (1 : (ringCatSheaf R).obj.obj (op W.left))
  have h1 := (modulePullbackPointValue_linear r O p).2 c o
  have h2 := congrArg (fun z => (ρ.hom.app O).val.app (op W) z) h1
  have h3 : (ρ.hom.app O).val.app (op W) (modulePullbackPointValue r O p (c • o)) = c • o := by
    refine (isNormalizedSliceRestriction_pointValue R U r e ρ h O p (𝟙 W.left)
      (sliceIdentityPoint_spec R U r e W) (c • o)).trans ?_
    exact congrArg (fun k => k.hom (c • o)) (O.val.map_id (op W.left))
  have h4 : (ρ.hom.app O).val.app (op W) (modulePullbackPointValue r O p o) = o := by
    refine (isNormalizedSliceRestriction_pointValue R U r e ρ h O p (𝟙 W.left)
      (sliceIdentityPoint_spec R U r e W) o).trans ?_
    exact congrArg (fun k => k.hom o) (O.val.map_id (op W.left))
  have h5 := ((ρ.hom.app O).val.app (op W)).hom.map_smul
    (show (ringCatSheaf (R.over U)).obj.obj (op W) from
      cotangentPulledBackRingSections r.geometric r.structureMap p c) (modulePullbackPointValue r O p o)
  have h6 := h3.symm.trans (h2.trans (h5.trans (congrArg (fun z => (show (ringCatSheaf (R.over U)).obj.obj
    (op W) from cotangentPulledBackRingSections r.geometric r.structureMap p c) • z) h4)))
  have h7 : c * (1 : (ringCatSheaf R).obj.obj (op W.left)) =
      (show (ringCatSheaf R).obj.obj (op W.left) from
        cotangentPulledBackRingSections r.geometric r.structureMap p c) * 1 := h6
  rw [mul_one, mul_one] at h7
  exact h7.symm

end HodgeAtoms.Stack
