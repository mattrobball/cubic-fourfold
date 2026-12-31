module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_presheaf_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.finite_product_comm_ring_object_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] CategoryTheory.Functor.Braided.ofChosenFiniteProducts

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of ring sheaves on scheme charts is the transport of the underlying
sheaf of sets along the chart restriction. -/
@[blueprint "big_flat_ring_bridge_right"]
theorem bigFlatRingBridgeRight
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    let D := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun A : SchemeChartEtaleObjectData X => A.object)
    let EK := (Sheaf.sheafCommRingEquivCommRingObj.{1, 1} K).functor
    let H2 := sheafToPresheaf K (Type 1) ⋙
      (Functor.whiskeringLeft _ _ (Type 1)).obj q.op
    let T2 := (finiteProductCommRingObjectTransport.1 _ _ H2).1
    let W := @presheafCommRingEquiv.{_, _, 1} D _
    Nonempty ((sheafToPresheaf K CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj q.op) ≅
          EK ⋙ T2 ⋙ W.inverse) := by
  let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    site.siteTopology
  let q := schemeChartToBigFlat F ⋙
    (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
  let D := InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
    (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  let _ : MonoidalCategory (Sheaf K (Type 1)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Dᵒᵖ ⥤ Type 1) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let EK := (Sheaf.sheafCommRingEquivCommRingObj.{1, 1} K).functor
  let H2 := sheafToPresheaf K (Type 1) ⋙
    (Functor.whiskeringLeft _ _ (Type 1)).obj q.op
  have hH2 : CategoryTheory.Limits.PreservesFiniteProducts H2 := by
    letI : CategoryTheory.Limits.PreservesFiniteProducts (sheafToPresheaf K (Type 1)) :=
      inferInstance
    letI : CategoryTheory.Limits.PreservesFiniteProducts
        ((Functor.whiskeringLeft _ _ (Type 1)).obj q.op) := inferInstance
    infer_instance
  letI : @BraidedCategory (Sheaf K (Type 1)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI := hH2
  let hB : H2.Braided := Functor.Braided.ofChosenFiniteProducts H2
  letI : H2.Monoidal := hB.toMonoidal
  let T2 := (finiteProductCommRingObjectTransport.1 _ _ H2).1
  let W := @presheafCommRingEquiv.{_, _, 1} D _
  have hμ : ∀ (X Y : Sheaf K (Type 1)) (U : Dᵒᵖ)
      (x : X.obj.obj (q.op.obj U)) (y : Y.obj.obj (q.op.obj U)),
      (Functor.LaxMonoidal.μ H2 X Y).app U (x, y) = (x, y) := by
    intro X Y U x y
    have hfst : (H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U =
        SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      rfl
    have hsnd : (H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U =
        SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      rfl
    have hfst' : (Functor.LaxMonoidal.μ H2 X Y).app U ≫
        SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) =
          SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U)
          = (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            (H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U := by rw [hfst]
        _ = (Functor.LaxMonoidal.μ H2 X Y ≫
            H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.fst (H2.obj X) (H2.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_fst H2 X Y) U
        _ = SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := rfl
    have hsnd' : (Functor.LaxMonoidal.μ H2 X Y).app U ≫
        SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) =
          SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U)
          = (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            (H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U := by rw [hsnd]
        _ = (Functor.LaxMonoidal.μ H2 X Y ≫
            H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.snd (H2.obj X) (H2.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_snd H2 X Y) U
        _ = SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := rfl
    have hμ' : (Functor.LaxMonoidal.μ H2 X Y).app U = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hfst'
      · exact hsnd'
    change (Functor.LaxMonoidal.μ H2 X Y).app U (x, y) = (x, y)
    rw [hμ']
    rfl
  let L := sheafToPresheaf K CommRingCat.{1} ⋙
    (Functor.whiskeringLeft _ _ _).obj q.op
  let R := EK ⋙ T2 ⋙ W.inverse
  let c : ∀ A : Sheaf K CommRingCat.{1}, L.obj A ≅ R.obj A := fun A =>
    NatIso.ofComponents
      (fun U => RingEquiv.toCommRingCatIso
        (R := A.obj.obj (q.op.obj U))
        (S := (R.obj A).obj U)
        { Equiv.refl (A.obj.obj (q.op.obj U)) with
          map_mul' := fun x y => by
            let RA := EK.obj A
            refine Eq.trans ?_ ((congrArg (fun p => ConcreteCategory.hom
              ((MonObj.mul (X := RA.X)).hom.app (q.op.obj U)) p)
              (hμ RA.X RA.X U x y)).symm.trans ?_)
            · rfl
            · rfl
          map_add' := fun x y => by
            let RA := EK.obj A
            refine Eq.trans ?_ ((congrArg (fun p => ConcreteCategory.hom
              ((AddMonObj.add (X := RA.X)).hom.app (q.op.obj U)) p)
              (hμ RA.X RA.X U x y)).symm.trans ?_)
            · rfl
            · rfl })
      (by intros; ext; rfl)
  refine ⟨NatIso.ofComponents c ?_⟩
  intro A B f
  ext U x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Explicit iso form of `bigFlatRingBridgeRight` (same construction; not wrapped in
`Nonempty`). -/
@[no_expose]
noncomputable def bigFlatRingBridgeRightIso
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    let D := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun A : SchemeChartEtaleObjectData X => A.object)
    let EK := (Sheaf.sheafCommRingEquivCommRingObj.{1, 1} K).functor
    let H2 := sheafToPresheaf K (Type 1) ⋙
      (Functor.whiskeringLeft _ _ (Type 1)).obj q.op
    let T2 := (finiteProductCommRingObjectTransport.1 _ _ H2).1
    let W := @presheafCommRingEquiv.{_, _, 1} D _
    (sheafToPresheaf K CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj q.op) ≅
          EK ⋙ T2 ⋙ W.inverse := by
  let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    site.siteTopology
  let q := schemeChartToBigFlat F ⋙
    (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
  let D := InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
    (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)
  let _ : MonoidalCategory (Sheaf K (Type 1)) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Dᵒᵖ ⥤ Type 1) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let EK := (Sheaf.sheafCommRingEquivCommRingObj.{1, 1} K).functor
  let H2 := sheafToPresheaf K (Type 1) ⋙
    (Functor.whiskeringLeft _ _ (Type 1)).obj q.op
  have hH2 : CategoryTheory.Limits.PreservesFiniteProducts H2 := by
    letI : CategoryTheory.Limits.PreservesFiniteProducts (sheafToPresheaf K (Type 1)) :=
      inferInstance
    letI : CategoryTheory.Limits.PreservesFiniteProducts
        ((Functor.whiskeringLeft _ _ (Type 1)).obj q.op) := inferInstance
    infer_instance
  letI : @BraidedCategory (Sheaf K (Type 1)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI := hH2
  let hB : H2.Braided := Functor.Braided.ofChosenFiniteProducts H2
  letI : H2.Monoidal := hB.toMonoidal
  let T2 := (finiteProductCommRingObjectTransport.1 _ _ H2).1
  let W := @presheafCommRingEquiv.{_, _, 1} D _
  have hμ : ∀ (X Y : Sheaf K (Type 1)) (U : Dᵒᵖ)
      (x : X.obj.obj (q.op.obj U)) (y : Y.obj.obj (q.op.obj U)),
      (Functor.LaxMonoidal.μ H2 X Y).app U (x, y) = (x, y) := by
    intro X Y U x y
    have hfst : (H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U =
        SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      rfl
    have hsnd : (H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U =
        SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      rfl
    have hfst' : (Functor.LaxMonoidal.μ H2 X Y).app U ≫
        SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) =
          SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U)
          = (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            (H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U := by rw [hfst]
        _ = (Functor.LaxMonoidal.μ H2 X Y ≫
            H2.map (SemiCartesianMonoidalCategory.fst X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.fst (H2.obj X) (H2.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_fst H2 X Y) U
        _ = SemiCartesianMonoidalCategory.fst ((H2.obj X).obj U) ((H2.obj Y).obj U) := rfl
    have hsnd' : (Functor.LaxMonoidal.μ H2 X Y).app U ≫
        SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) =
          SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U)
          = (Functor.LaxMonoidal.μ H2 X Y).app U ≫
            (H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U := by rw [hsnd]
        _ = (Functor.LaxMonoidal.μ H2 X Y ≫
            H2.map (SemiCartesianMonoidalCategory.snd X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.snd (H2.obj X) (H2.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_snd H2 X Y) U
        _ = SemiCartesianMonoidalCategory.snd ((H2.obj X).obj U) ((H2.obj Y).obj U) := rfl
    have hμ' : (Functor.LaxMonoidal.μ H2 X Y).app U = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hfst'
      · exact hsnd'
    change (Functor.LaxMonoidal.μ H2 X Y).app U (x, y) = (x, y)
    rw [hμ']
    rfl
  let L := sheafToPresheaf K CommRingCat.{1} ⋙
    (Functor.whiskeringLeft _ _ _).obj q.op
  let R := EK ⋙ T2 ⋙ W.inverse
  let c : ∀ A : Sheaf K CommRingCat.{1}, L.obj A ≅ R.obj A := fun A =>
    NatIso.ofComponents
      (fun U => RingEquiv.toCommRingCatIso
        (R := A.obj.obj (q.op.obj U))
        (S := (R.obj A).obj U)
        { Equiv.refl (A.obj.obj (q.op.obj U)) with
          map_mul' := fun x y => by
            let RA := EK.obj A
            refine Eq.trans ?_ ((congrArg (fun p => ConcreteCategory.hom
              ((MonObj.mul (X := RA.X)).hom.app (q.op.obj U)) p)
              (hμ RA.X RA.X U x y)).symm.trans ?_)
            · rfl
            · rfl
          map_add' := fun x y => by
            let RA := EK.obj A
            refine Eq.trans ?_ ((congrArg (fun p => ConcreteCategory.hom
              ((AddMonObj.add (X := RA.X)).hom.app (q.op.obj U)) p)
              (hμ RA.X RA.X U x y)).symm.trans ?_)
            · rfl
            · rfl })
      (by intros; ext; rfl)
  exact NatIso.ofComponents c (by
    intro A B f
    ext U x
    rfl)

end HodgeAtoms.Stack
