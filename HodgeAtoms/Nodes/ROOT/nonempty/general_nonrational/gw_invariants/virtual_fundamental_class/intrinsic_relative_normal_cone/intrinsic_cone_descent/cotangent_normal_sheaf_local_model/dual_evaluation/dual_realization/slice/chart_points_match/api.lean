module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_points_match

/-!
# The condition that two points match
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (eEt : rEt.geometric.L ≅ J.overPullback (Type (u + 1)) U)
  (eFl : rFl.geometric.L ≅ K.overPullback (Type (u + 1)) V)

/-- Two points match exactly when their images around the square of the slices agree. -/
theorem chartPointsMatch_iff {B : Over U} {W : Over V}
    (p : (v.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).obj.obj
      (op W.left))
    (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj
      (op W)) :
    ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q ↔
      (square.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj B.left))).hom.app
          (op W) (show ((rEt.comp vSlice).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
              (yoneda.obj B.left))).obj.obj (op W) from
            (vSlice.geometric.L.map (((sheafificationAdjunction (J.over U) (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm (sliceIdentityPoint R U rEt eEt B)))).hom.app (op W) q) =
        (show ((v.comp rFl).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
            (yoneda.obj B.left))).obj.obj (op W) from
          (rFl.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm p))).hom.app (op W) (sliceIdentityPoint T V rFl eFl W)) :=
  Iff.rfl

end HodgeAtoms.Stack
