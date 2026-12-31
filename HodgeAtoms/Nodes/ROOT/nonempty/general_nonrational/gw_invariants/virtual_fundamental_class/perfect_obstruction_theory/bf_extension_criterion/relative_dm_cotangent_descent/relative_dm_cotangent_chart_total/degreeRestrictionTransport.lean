module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionTransportIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionTransportCounit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionTransportRight
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.EquivariantQuasicoherentPullback.Reindexing
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.ClosedImmersionBaseChangeAssembly

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe u

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local instance (priority := high) instBraidedSheafTypeTransport
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C} :
    BraidedCategory (Sheaf J (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

private lemma sheafCommRing_counit_obj_eq {D : Type (u + 1)} [SmallCategory D]
    {K : GrothendieckTopology D} (R : CommRingObjCat (Sheaf K (Type (u + 1)))) :
    (((Sheaf.sheafCommRingEquivCommRingObj K).inverse ⋙
      (Sheaf.sheafCommRingEquivCommRingObj K).functor).obj R).X = R.X := rfl

private theorem ringTransport_counit_forget
    {D E : Type (u + 1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts G] (R : CommRingObjCat (Sheaf K (Type (u + 1)))) :
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EK := Sheaf.sheafCommRingEquivCommRingObj K
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let T := finiteProductCommRingObjectTransport.1
    let e := EL.inverse.mapIso ((T _ _ G).1.mapIso (EK.counitIso.app R))
    let h : (sheafCompose L (forget CommRingCat.{u + 1})).obj
        (EL.inverse.obj ((T _ _ G).1.obj ((EK.inverse ⋙ EK.functor).obj R))) =
      (sheafCompose L (forget CommRingCat.{u + 1})).obj
        (EL.inverse.obj ((T _ _ G).1.obj ((𝟭 _).obj R))) :=
      congrArg G.obj (sheafCommRing_counit_obj_eq R)
    (sheafCompose L (forget CommRingCat.{u + 1})).map e.hom = eqToHom h := by
  letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  let EK := Sheaf.sheafCommRingEquivCommRingObj K
  have h : (EK.counitIso.hom.app R).hom = 𝟙 _ :=
    Sheaf.sheafCommRingEquivCommRingObj_counit_hom_underlying K R
  have hg : G.map (EK.counitIso.hom.app R).hom = 𝟙 _ := by
    rw [h]
    exact G.map_id _
  exact hg.trans (eqToHom_refl _ _).symm

private theorem ringTransport_counit_inv_forget
    {D E : Type (u + 1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts G] (R : CommRingObjCat (Sheaf K (Type (u + 1)))) :
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EK := Sheaf.sheafCommRingEquivCommRingObj K
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let T := finiteProductCommRingObjectTransport.1
    let e := EL.inverse.mapIso ((T _ _ G).1.mapIso (EK.counitIso.symm.app R))
    let h : (sheafCompose L (forget CommRingCat.{u + 1})).obj
        (EL.inverse.obj ((T _ _ G).1.obj ((𝟭 _).obj R))) =
      (sheafCompose L (forget CommRingCat.{u + 1})).obj
        (EL.inverse.obj ((T _ _ G).1.obj ((EK.inverse ⋙ EK.functor).obj R))) :=
      (congrArg G.obj (sheafCommRing_counit_obj_eq R)).symm
    (sheafCompose L (forget CommRingCat.{u + 1})).map e.hom = eqToHom h := by
  letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  let EK := Sheaf.sheafCommRingEquivCommRingObj K
  have h : (EK.counitIso.inv.app R).hom = 𝟙 _ :=
    Sheaf.sheafCommRingEquivCommRingObj_counit_inv_underlying K R
  have hg : G.map (EK.counitIso.inv.app R).hom = 𝟙 _ := by
    rw [h]
    exact G.map_id _
  exact hg.trans (eqToHom_refl _ _).symm

private theorem ringTransport_comp_forget
    {C D E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (F : Sheaf J (Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    (R : CommRingObjCat (Sheaf J (Type (u + 1)))) :
    letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let c := finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))) (Sheaf L (Type (u + 1))) F G
    (sheafCompose L (forget CommRingCat.{u + 1})).map
      (EL.inverse.mapIso (c.app R)).hom = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext W x
  rfl

private theorem ringTransport_comp_inv_forget
    {C D E : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    (F : Sheaf J (Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
    (G : Sheaf K (Type (u + 1)) ⥤ Sheaf L (Type (u + 1)))
    [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    (R : CommRingObjCat (Sheaf J (Type (u + 1)))) :
    letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EL := Sheaf.sheafCommRingEquivCommRingObj L
    let c := finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))) (Sheaf L (Type (u + 1))) F G
    (sheafCompose L (forget CommRingCat.{u + 1})).map
      (EL.inverse.mapIso (c.symm.app R)).hom = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext W x
  rfl

private theorem ringTransport_iso_forget
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F G : Sheaf J (Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
    [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    (e : F ≅ G) (R : CommRingObjCat (Sheaf J (Type (u + 1)))) :
    letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
    let EK := Sheaf.sheafCommRingEquivCommRingObj K
    let t := finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))) F G e
    (sheafCompose K (forget CommRingCat.{u + 1})).map
      (EK.inverse.mapIso (t.1.app R)).hom = e.hom.app R.X := by
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  letI : G.Braided := Functor.Braided.ofChosenFiniteProducts G
  exact eq_of_heq ((finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))) F G e).2.1 R)

private lemma eqToHom_comp_mid_eqToHom {C : Type*} [Category C] {X Y : C}
    (f : X ⟶ Y) (p : X = X) (q : Y = Y) :
    eqToHom p ≫ f ≫ eqToHom q = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_seven {C : Type*} [Category C] {X Y : C}
    (f : X ⟶ Y) (p : X = X) (q : Y = Y) :
    𝟙 X ≫ (eqToHom p ≫ (𝟙 X ≫ (f ≫ (𝟙 Y ≫ (eqToHom q ≫ 𝟙 Y))))) = f := by
  rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  exact eqToHom_comp_mid_eqToHom f p q

private lemma map_comp_seven_of_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X0 X1 X2 X3 X4 X5 X6 X7 : C}
    (a1 : X0 ⟶ X1) (a2 : X1 ⟶ X2) (a3 : X2 ⟶ X3) (a4 : X3 ⟶ X4)
    (a5 : X4 ⟶ X5) (a6 : X5 ⟶ X6) (a7 : X6 ⟶ X7)
    (h01 : F.obj X0 = F.obj X1) (h12 : F.obj X1 = F.obj X2) (h23 : F.obj X2 = F.obj X3)
    (h45 : F.obj X4 = F.obj X5) (h56 : F.obj X5 = F.obj X6) (h67 : F.obj X6 = F.obj X7)
    (m : F.obj X3 ⟶ F.obj X4)
    (h1 : F.map a1 = eqToHom h01) (h2 : F.map a2 = eqToHom h12) (h3 : F.map a3 = eqToHom h23)
    (h4 : F.map a4 = m)
    (h5 : F.map a5 = eqToHom h45) (h6 : F.map a6 = eqToHom h56) (h7 : F.map a7 = eqToHom h67) :
    F.map (a1 ≫ (a2 ≫ (a3 ≫ (a4 ≫ (a5 ≫ (a6 ≫ a7)))))) =
      eqToHom (h01.trans (h12.trans h23)) ≫ m ≫ eqToHom (h45.trans (h56.trans h67)) := by
  simp only [Functor.map_comp, h1, h2, h3, h4, h5, h6, h7,
    eqToHom_trans_assoc, eqToHom_trans]


private lemma map_comp_seven_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X0 X1 X2 X3 X4 X5 X6 X7 : C}
    (a1 : X0 ⟶ X1) (a2 : X1 ⟶ X2) (a3 : X2 ⟶ X3) (a4 : X3 ⟶ X4)
    (a5 : X4 ⟶ X5) (a6 : X5 ⟶ X6) (a7 : X6 ⟶ X7)
    (h01 : F.obj X0 = F.obj X1) (h12 : F.obj X1 = F.obj X2) (h23 : F.obj X2 = F.obj X3)
    (h45 : F.obj X4 = F.obj X5) (h56 : F.obj X5 = F.obj X6) (h67 : F.obj X6 = F.obj X7)
    (m : F.obj X3 ⟶ F.obj X4)
    (h1 : F.map a1 = eqToHom h01) (h2 : F.map a2 = eqToHom h12) (h3 : F.map a3 = eqToHom h23)
    (h4 : F.map a4 = m)
    (h5 : F.map a5 = eqToHom h45) (h6 : F.map a6 = eqToHom h56) (h7 : F.map a7 = eqToHom h67) :
    HEq (F.map (a1 ≫ (a2 ≫ (a3 ≫ (a4 ≫ (a5 ≫ (a6 ≫ a7))))))) m := by
  have h := map_comp_seven_of_eqToHom F a1 a2 a3 a4 a5 a6 a7
    h01 h12 h23 h45 h56 h67 m h1 h2 h3 h4 h5 h6 h7
  exact (CategoryTheory.conj_eqToHom_iff_heq' _ m
    (h01.trans (h12.trans h23)) (h45.trans (h56.trans h67))).1 h

set_option profiler true in
private theorem transportAlphaCR_comp_forget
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
    (sheafCompose KX (forget CommRingCat.{u + 1})).map
      (transportAlphaCR_comp g gn FY FX iL A).hom =
        iL.hom.app ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A) := by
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
  let r₀ : CommRingObjCat (Sheaf JY (Type (u + 1))) := EJY.functor.obj A
  let rY : CommRingObjCat (Sheaf KY (Type (u + 1))) := (T _ _ resY).1.obj r₀
  let rX : CommRingObjCat (Sheaf JX (Type (u + 1))) := (T _ _ g.L).1.obj r₀
  let e1 := (Sheaf.ringedInverseImage gn).mapIso (transportAlongPushforwardIso FY A).symm
  let e2 := EK.inverse.mapIso
    ((T _ _ gn.L).1.mapIso (EKY.counitIso.app rY))
  let e3 := EK.inverse.mapIso (c1.symm.app r₀)
  let e4 := EK.inverse.mapIso (tIso.1.app r₀)
  let e5 := EK.inverse.mapIso (c2.app r₀)
  let e6 := EK.inverse.mapIso
    ((T _ _ resX).1.mapIso (EJ.counitIso.symm.app rX))
  let e7 := transportAlongPushforwardIso (J := KX) FX ((Sheaf.ringedInverseImage g).obj A)
  let U := (resY ⋙ gn.L).obj (fY.obj A)
  let V := (g.L ⋙ resX).obj (fY.obj A)
  have hc : (transportAlphaCR_comp g gn FY FX iL A).hom =
      (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6 ≪≫ e7).hom :=
    transportAlphaCR_comp_hom g gn FY FX iL A
  have h1 : fK.map e1.hom = 𝟙 U := by
    change gn.L.map ((sheafCompose KY (forget CommRingCat.{u + 1})).map
      (transportAlongPushforwardIso FY A).inv) = 𝟙 U
    rw [transportAlongPushforwardIso_inv_forget FY A]
    exact gn.L.map_id _
  have h2 : fK.map e2.hom = 𝟙 U := ringTransport_counit_forget_id gn.L rY
  have h3 : fK.map e3.hom = 𝟙 U := ringTransport_comp_inv_forget resY gn.L r₀
  have h4 : fK.map e4.hom = (iL.hom.app (fY.obj A) : U ⟶ V) :=
    ringTransport_iso_forget (resY ⋙ gn.L) (g.L ⋙ resX) iL r₀
  have h5 : fK.map (e5.hom ≫ e6.hom ≫ e7.hom) = 𝟙 V :=
    transportAlphaCR_rightComp (JY := JY) (JX := JX) (KX := KX) g FX A
  rw [hc]
  change fK.map (e1.hom ≫ e2.hom ≫ e3.hom ≫ e4.hom ≫
    (e5.hom ≫ e6.hom ≫ e7.hom)) = (iL.hom.app (fY.obj A) : U ⟶ V)
  have hmap5 :
      ∀ {Y0 Y1 Y2 Y3 Y4 Y5 : Sheaf KX CommRingCat.{u + 1}}
        (m1 : Y0 ⟶ Y1) (m2 : Y1 ⟶ Y2) (m3 : Y2 ⟶ Y3) (m4 : Y3 ⟶ Y4) (m5 : Y4 ⟶ Y5),
        fK.map (m1 ≫ m2 ≫ m3 ≫ m4 ≫ m5) =
          fK.map m1 ≫ fK.map m2 ≫ fK.map m3 ≫ fK.map m4 ≫ fK.map m5 :=
    fun m1 m2 m3 m4 m5 =>
      (congrArg fK.map ((Category.assoc m1 (m2 ≫ m3 ≫ m4) m5).trans
        (Stacks.CategoryTheory.comp_assoc₅ m1 m2 m3 m4 m5)).symm).trans
        (Stacks.StacksDraft.DerivedStalkAssemblyChase.map_comp₅ fK m1 m2 m3 m4 m5)
  have hcomp := hmap5 e1.hom e2.hom e3.hom e4.hom (e5.hom ≫ e6.hom ≫ e7.hom)
  have hvals := Stacks.CategoryTheory.comp₅_congr h1 h2 h3 h4 h5
  let f0 : U ⟶ V := iL.hom.app (fY.obj A)
  have hleft : 𝟙 U ≫ 𝟙 U ≫ 𝟙 U ≫ f0 ≫ 𝟙 V = 𝟙 U ≫ f0 ≫ 𝟙 V :=
    (Category.id_comp (𝟙 U ≫ 𝟙 U ≫ f0 ≫ 𝟙 V)).trans
      (Category.id_comp (𝟙 U ≫ f0 ≫ 𝟙 V))
  exact hcomp.trans (hvals.trans (hleft.trans
    (Stacks.CategoryTheory.id_comp_comp_id f0).symm))

/-- Transport a natural isomorphism `resY ⋙ gn.L ≅ g.L ⋙ resX` of sheaves of types
to a natural isomorphism on sheaves of commutative rings. -/
def transportAlphaCR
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
      g.L ⋙ FX.sheafPushforwardContinuous (Type (u + 1)) KX JX) :
    FY.sheafPushforwardContinuous CommRingCat.{u + 1} KY JY ⋙ Sheaf.ringedInverseImage gn ≅
      Sheaf.ringedInverseImage g ⋙ FX.sheafPushforwardContinuous CommRingCat.{u + 1} KX JX :=
  NatIso.ofComponents (fun A => (transportAlphaCR_comp g gn FY FX iL A)) fun {A B} f => by
    apply (sheafCompose KX (forget CommRingCat.{u + 1})).map_injective
    let fY := sheafCompose JY (forget CommRingCat.{u + 1})
    let fK := sheafCompose KX (forget CommRingCat.{u + 1})
    have hL : fK.map (transportAlphaCR_comp g gn FY FX iL A).hom = iL.hom.app (fY.obj A) :=
      transportAlphaCR_comp_forget g gn FY FX iL A
    have hR : fK.map (transportAlphaCR_comp g gn FY FX iL B).hom = iL.hom.app (fY.obj B) :=
      transportAlphaCR_comp_forget g gn FY FX iL B
    rw [fK.map_comp, fK.map_comp, hL, hR]
    exact iL.hom.naturality (fY.map f)

/-- Forgetting the ring structure on `transportAlphaCR` recovers `iL`. -/
theorem transportAlphaCR_forget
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
    (sheafCompose KX (forget CommRingCat.{u + 1})).map ((transportAlphaCR g gn FY FX iL).hom.app A) =
      iL.hom.app ((sheafCompose JY (forget CommRingCat.{u + 1})).obj A) :=
  transportAlphaCR_comp_forget g gn FY FX iL A

end HodgeAtoms.Stack
