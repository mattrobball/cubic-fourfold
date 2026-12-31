module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
public import Mathlib.CategoryTheory.Sites.CoverLifting

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
universe u
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
local instance (priority := high) instBraidedSheafType
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C} :
    BraidedCategory (Sheaf J (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

def transportAlphaCR_comp
    {CY CX DY DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX]
    [SmallCategory DY] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX}
    {KY : GrothendieckTopology DY} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (gn : GeometricMorphism KY KX)
    (FY : DY ⥤ CY) [FY.IsContinuous KY JY]
    (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    [PreservesFiniteProducts (FY.sheafPushforwardContinuous (Type (u + 1)) KY JY)]
    [PreservesFiniteProducts (FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)]
    (iL : FY.sheafPushforwardContinuous (Type (u + 1)) KY JY ⋙ gn.L ≅
      g.L ⋙ FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)
    (A : Sheaf JY CommRingCat.{u + 1}) : (FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY ⋙ Sheaf.ringedInverseImage gn).obj A ≅
        (Sheaf.ringedInverseImage g ⋙ FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX).obj A := by
  let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : PreservesFiniteLimits gn.L := gn.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  letI : gn.L.Braided := Functor.Braided.ofChosenFiniteProducts gn.L
  letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
  letI : resY.Braided := Functor.Braided.ofChosenFiniteProducts resY
  let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
  let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
  let EKY := Sheaf.sheafCommRingEquivCommRingObj KY
  let EK := Sheaf.sheafCommRingEquivCommRingObj KX
  let T := finiteProductCommRingObjectTransport.1
  let tIso := finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf KX (Type (u + 1)))
    (resY ⋙ gn.L) (g.L ⋙ resX) iL
  let c1 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf KY (Type (u + 1))) (Sheaf KX (Type (u + 1))) resY gn.L
  let c2 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
  let fY := sheafCompose JY (forget CommRingCat.{u + 1})
  let fK := sheafCompose KX (forget CommRingCat.{u + 1})
  let e1 := (Sheaf.ringedInverseImage gn).mapIso (transportAlongPushforwardIso FY A).symm
  let e2 := EK.inverse.mapIso
    ((T _ _ gn.L).1.mapIso (EKY.counitIso.app ((T _ _ resY).1.obj (EJY.functor.obj A))))
  let e3 := EK.inverse.mapIso (c1.symm.app (EJY.functor.obj A))
  let e4 := EK.inverse.mapIso (tIso.1.app (EJY.functor.obj A))
  let e5 := EK.inverse.mapIso (c2.app (EJY.functor.obj A))
  let e6 := EK.inverse.mapIso
    ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app ((T _ _ g.L).1.obj (EJY.functor.obj A))))
  let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6 ≪≫ e7


theorem transportAlphaCR_comp_hom
    {CY CX DY DX : Type (u + 1)} [SmallCategory CY] [SmallCategory CX]
    [SmallCategory DY] [SmallCategory DX]
    {JY : GrothendieckTopology CY} {JX : GrothendieckTopology CX}
    {KY : GrothendieckTopology DY} {KX : GrothendieckTopology DX}
    (g : GeometricMorphism JY JX) (gn : GeometricMorphism KY KX)
    (FY : DY ⥤ CY) [FY.IsContinuous KY JY]
    (FX : DX ⥤ CX) [FX.IsContinuous KX JX]
    [PreservesFiniteProducts (FY.sheafPushforwardContinuous (Type (u + 1)) KY JY)]
    [PreservesFiniteProducts (FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)]
    (iL : FY.sheafPushforwardContinuous (Type (u + 1)) KY JY ⋙ gn.L ≅
      g.L ⋙ FX.sheafPushforwardContinuous (Type (u + 1)) KX JX)
    (A : Sheaf JY CommRingCat.{u + 1}) :
  let resX := FX.sheafPushforwardContinuous (Type (u + 1)) KX JX
  let resY := FY.sheafPushforwardContinuous (Type (u + 1)) KY JY
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : PreservesFiniteLimits gn.L := gn.preservesFiniteLimits
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  letI : gn.L.Braided := Functor.Braided.ofChosenFiniteProducts gn.L
  letI : resX.Braided := Functor.Braided.ofChosenFiniteProducts resX
  letI : resY.Braided := Functor.Braided.ofChosenFiniteProducts resY
  let EJY := Sheaf.sheafCommRingEquivCommRingObj JY
  let EJ := Sheaf.sheafCommRingEquivCommRingObj JX
  let EKY := Sheaf.sheafCommRingEquivCommRingObj KY
  let EK := Sheaf.sheafCommRingEquivCommRingObj KX
  let T := finiteProductCommRingObjectTransport.1
  let tIso := finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf KX (Type (u + 1)))
    (resY ⋙ gn.L) (g.L ⋙ resX) iL
  let c1 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf KY (Type (u + 1))) (Sheaf KX (Type (u + 1))) resY gn.L
  let c2 := finiteProductCommRingObjectTransport.2.2.1
    (Sheaf JY (Type (u + 1))) (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))) g.L resX
  let fY := sheafCompose JY (forget CommRingCat.{u + 1})
  let fK := sheafCompose KX (forget CommRingCat.{u + 1})
  let e1 := (Sheaf.ringedInverseImage gn).mapIso (transportAlongPushforwardIso FY A).symm
  let e2 := EK.inverse.mapIso
    ((T _ _ gn.L).1.mapIso (EKY.counitIso.app ((T _ _ resY).1.obj (EJY.functor.obj A))))
  let e3 := EK.inverse.mapIso (c1.symm.app (EJY.functor.obj A))
  let e4 := EK.inverse.mapIso (tIso.1.app (EJY.functor.obj A))
  let e5 := EK.inverse.mapIso (c2.app (EJY.functor.obj A))
  let e6 := EK.inverse.mapIso
    ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app ((T _ _ g.L).1.obj (EJY.functor.obj A))))
  let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A);
  (transportAlphaCR_comp g gn FY FX iL A).hom =
    (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6 ≪≫ e7).hom := by
  rfl

end HodgeAtoms.Stack
