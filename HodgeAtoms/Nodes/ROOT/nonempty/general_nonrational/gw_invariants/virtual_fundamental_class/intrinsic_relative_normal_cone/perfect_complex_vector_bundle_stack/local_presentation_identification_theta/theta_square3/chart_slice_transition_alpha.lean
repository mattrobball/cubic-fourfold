module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition
import Mathlib.CategoryTheory.Limits.Preserves.Finite

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Changing a functor along an equality moves the canonical comparison of composites. -/
theorem map_comp_eqToHom_app {c a a' : Type*} [Category* c] [Category* a] [Category* a']
    {G G₀ : a ⥤ a'} (hG : G = G₀) {P : c ⥤ a} {P' : c ⥤ a'} (h₀ : P ⋙ G₀ = P')
    (h : P ⋙ G = P') {X : a} {Y : c} (e : X ⟶ P.obj Y) :
    G.map e ≫ (eqToHom h).app Y = (eqToHom hG).app X ≫ G₀.map e ≫ (eqToHom h₀).app Y := by
  subst hG
  simp

/-- Changing a functor along an equality moves the canonical comparison of composites, on the
other side. -/
theorem eqToHom_app_comp_map {c a a' : Type*} [Category* c] [Category* a] [Category* a']
    {G G₀ : a ⥤ a'} (hG : G = G₀) {P : c ⥤ a} {P' : c ⥤ a'} (h₀ : P ⋙ G₀ = P')
    (h : P ⋙ G = P') {X : a} {Y : c} (m : P.obj Y ⟶ X) :
    (eqToHom h.symm).app Y ≫ G.map m =
      (eqToHom h₀.symm).app Y ≫ G₀.map m ≫ (eqToHom hG.symm).app X := by
  subst hG
  simp

/-- The transition square of two chart-slice data and the transformation behind the base change of
module direct images are the same comparison of inverse images of sheaves of sets, once the
inverse image along a slice morphism is written as restriction. -/
theorem chartSliceTransitionSquare_alpha_app
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b))
    (ν : (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) ⋙
        dat'.vA.geometric.L ⟶
      dat.vA.geometric.L ⋙
        (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V))
    (hν : ∀ Y, ν.app (dat.rEt.geometric.L.obj Y) =
        dat'.vA.geometric.L.map
          (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
            (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y) ≫
        dat'.square.toGeometricIso.alpha.hom.app Y ≫
        dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (inv (dat.square.toGeometricIso.alpha.hom.app Y))) :
    (chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat).toGeometricIso.alpha.hom =
      Functor.whiskerRight (eqToHom (sliceMapRingedMorphism_geometric_L R a))
          dat'.vA.geometric.L ≫ ν ≫
        Functor.whiskerLeft dat.vA.geometric.L
          (eqToHom (sliceMapRingedMorphism_geometric_L T b).symm) := by
  have hE := sliceMapRingedMorphism_geometric_L R a
  have hF := sliceMapRingedMorphism_geometric_L T b
  have : PreservesFiniteLimits dat.vA.geometric.L := dat.vA.geometric.preservesFiniteLimits
  have : PreservesFiniteLimits (sliceMapRingedMorphism T b).geometric.L :=
    (sliceMapRingedMorphism T b).geometric.preservesFiniteLimits
  have : PreservesFiniteLimits
      (dat.vA.geometric.L ⋙ (sliceMapRingedMorphism T b).geometric.L) :=
    comp_preservesFiniteLimits _ _
  refine slice_natTrans_ext U dat.rEt.geometric dat.eEt dat.tEt dat.hTautEt
    (G := dat.vA.geometric.L ⋙ (sliceMapRingedMorphism T b).geometric.L) (fun Y => ?_)
  have h₀E : J.overPullback (Type w) U ⋙
      (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) =
      J.overPullback (Type w) U' := (Stacks.inverseImage_eq J a (Type w)).symm
  have h₀F : K.overPullback (Type w) V ⋙
      (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V) =
      K.overPullback (Type w) V' := (Stacks.inverseImage_eq K b (Type w)).symm
  have hhE : J.overPullback (Type w) U ⋙ (sliceMapRingedMorphism R a).geometric.L =
      J.overPullback (Type w) U' := by rw [hE]; exact h₀E
  have hhF : K.overPullback (Type w) V ⋙ (sliceMapRingedMorphism T b).geometric.L =
      K.overPullback (Type w) V' := by rw [hF]; exact h₀F
  -- the two slice projection squares
  have p1 : (sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt dat.hStructEt
        dat'.hStructEt).toGeometricIso.alpha.hom.app Y =
      (eqToHom hE).app (dat.rEt.geometric.L.obj Y) ≫
        ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
          (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y := by
    have q := map_comp_eqToHom_app hE h₀E hhE (dat.eEt.hom.app Y)
    have i0 : (eqToHom h₀E).app Y = 𝟙 _ := by rw [eqToHom_app]; rfl
    rw [i0] at q
    have q' := congrArg (fun m => m ≫ dat'.eEt.inv.app Y) q
    rw [sliceProjTwoIso_alpha]
    refine Eq.trans ?_ (q'.trans ?_)
    · exact (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans (congrArg (fun m => (eqToHom hE).app _ ≫ m) ?_)
      exact (Category.assoc _ _ _).trans (congrArg (fun m => _ ≫ m) (Category.id_comp _))
  have p2 : (sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl
        dat'.hStructFl).toGeometricIso.alpha.inv.app (v.geometric.L.obj Y) ≫
        (sliceMapRingedMorphism T b).geometric.L.map
          (dat.square.toGeometricIso.alpha.inv.app Y) =
      dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (inv (dat.square.toGeometricIso.alpha.hom.app Y)) ≫
        (eqToHom hF.symm).app (dat.vA.geometric.L.obj (dat.rEt.geometric.L.obj Y)) := by
    have q := eqToHom_app_comp_map hF h₀F hhF
      (dat.eFl.inv.app (v.geometric.L.obj Y) ≫ dat.square.toGeometricIso.alpha.inv.app Y)
    have i0 : (eqToHom h₀F.symm).app (v.geometric.L.obj Y) = 𝟙 _ := by rw [eqToHom_app]; rfl
    have i1 : inv (dat.square.toGeometricIso.alpha.hom.app Y) =
        dat.square.toGeometricIso.alpha.inv.app Y :=
      IsIso.inv_eq_of_hom_inv_id (dat.square.toGeometricIso.alpha.hom_inv_id_app Y)
    rw [i0, Functor.map_comp, Functor.map_comp] at q
    have q' := congrArg (fun m => dat'.eFl.hom.app (v.geometric.L.obj Y) ≫ m) q
    rw [sliceProjTwoIso_alpha, i1]
    refine Eq.trans ?_ (q'.trans ?_)
    · simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
        Functor.whiskerRight_app, eqToIso.inv, Category.assoc]
    · refine congrArg (fun m => dat'.eFl.hom.app (v.geometric.L.obj Y) ≫ m) ?_
      exact (Category.id_comp _).trans (Category.assoc _ _ _)
  have hs := congrArg (fun i => i.hom.app Y)
    (chartSliceTransitionSquare_spec v a b chartMap chartMap' dat dat' hnat)
  have hs' : (chartSliceTransitionSquare v a b chartMap chartMap' dat dat'
        hnat).toGeometricIso.alpha.hom.app (dat.rEt.geometric.L.obj Y) =
      dat'.vA.geometric.L.map ((sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt
        dat.hStructEt dat'.hStructEt).toGeometricIso.alpha.hom.app Y) ≫
      dat'.square.toGeometricIso.alpha.hom.app Y ≫
      (sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl
        dat'.hStructFl).toGeometricIso.alpha.inv.app (v.geometric.L.obj Y) ≫
        (sliceMapRingedMorphism T b).geometric.L.map
          (dat.square.toGeometricIso.alpha.inv.app Y) := by
    refine hs.trans ?_
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]
    rfl
  rw [hs', p1, p2]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [hν Y]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
