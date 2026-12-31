module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_presheaf_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves


@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

attribute [local instance] CategoryTheory.Functor.Braided.ofChosenFiniteProducts

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the ring direct image agrees with transport of the restricted set direct
image under the sheaf and presheaf commutative ring equivalences. -/
@[blueprint "big_flat_ring_bridge_left"]
theorem bigFlatRingBridgeLeft
    {C E D : Type w} [SmallCategory C] [SmallCategory E] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology E}
    (g : GeometricMorphism J K) (p : D ⥤ C) :
    let H := g.R ⋙ sheafToPresheaf J (Type w) ⋙
      (Functor.whiskeringLeft _ _ (Type w)).obj p.op
    letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts H := by dsimp [H]; infer_instance
    letI : H.Braided := Functor.Braided.ofChosenFiniteProducts H
    let T := (finiteProductCommRingObjectTransport.1 _ _ H).1
    Nonempty ((Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{w} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op) ≅
          (Sheaf.sheafCommRingEquivCommRingObj.{w, w} K).functor ⋙ T ⋙
            (presheafCommRingEquiv (D := D)).inverse) := by
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : MonoidalCategory (Dᵒᵖ ⥤ Type w) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  letI : @BraidedCategory (Dᵒᵖ ⥤ Type w) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts g.R := inferInstance
  let bR : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  letI : g.R.Braided := bR
  let SQ := sheafToPresheaf J (Type w) ⋙
    (Functor.whiskeringLeft _ _ (Type w)).obj p.op
  have hSQ : PreservesFiniteProducts SQ := by
    letI : PreservesFiniteProducts (sheafToPresheaf J (Type w)) := inferInstance
    letI : PreservesFiniteProducts
        ((Functor.whiskeringLeft _ _ (Type w)).obj p.op) := inferInstance
    infer_instance
  letI := hSQ
  let bSQ : SQ.Braided := Functor.Braided.ofChosenFiniteProducts SQ
  letI : SQ.Braided := bSQ
  letI : SQ.Monoidal := bSQ.toMonoidal
  let H := g.R ⋙ SQ
  have hH : PreservesFiniteProducts H := by dsimp [H]; infer_instance
  letI := hH
  let bH : H.Braided := Functor.Braided.ofChosenFiniteProducts H
  letI : H.Braided := bH
  let EK := Sheaf.sheafCommRingEquivCommRingObj.{w, w} K
  let EJ := Sheaf.sheafCommRingEquivCommRingObj.{w, w} J
  let TR := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf J (Type w)) g.R).1
  let TSQ := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Dᵒᵖ ⥤ Type w) SQ).1
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) H).1
  let W := presheafCommRingEquiv (D := D)
  have hμ : ∀ (X Y : Sheaf J (Type w)) (U : Dᵒᵖ)
      (x : (SQ.obj X).obj U) (y : (SQ.obj Y).obj U),
      (Functor.LaxMonoidal.μ SQ X Y).app U (x, y) = (x, y) := by
    intro X Y U x y
    have hfst : (SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U =
        SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      rfl
    have hsnd : (SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U =
        SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      rfl
    have hfst' : (Functor.LaxMonoidal.μ SQ X Y).app U ≫
        SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) =
          SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U)
          = (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            (SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U := by rw [hfst]
        _ = (Functor.LaxMonoidal.μ SQ X Y ≫
            SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.fst (SQ.obj X) (SQ.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_fst SQ X Y) U
        _ = SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := rfl
    have hsnd' : (Functor.LaxMonoidal.μ SQ X Y).app U ≫
        SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) =
          SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U)
          = (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            (SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U := by rw [hsnd]
        _ = (Functor.LaxMonoidal.μ SQ X Y ≫
            SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.snd (SQ.obj X) (SQ.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_snd SQ X Y) U
        _ = SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := rfl
    have hμ' : (Functor.LaxMonoidal.μ SQ X Y).app U = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hfst'
      · exact hsnd'
    change (Functor.LaxMonoidal.μ SQ X Y).app U (x, y) = (x, y)
    rw [hμ']
    rfl
  let restrict := sheafToPresheaf J CommRingCat.{w} ⋙
    (Functor.whiskeringLeft _ _ _).obj p.op
  let hRestrict : restrict ≅ EJ.functor ⋙ TSQ ⋙ W.inverse :=
    NatIso.ofComponents
      (fun A => NatIso.ofComponents
        (fun U => RingEquiv.toCommRingCatIso
          (R := A.obj.obj (p.op.obj U))
          (S := ((EJ.functor ⋙ TSQ ⋙ W.inverse).obj A).obj U)
          { Equiv.refl (A.obj.obj (p.op.obj U)) with
            map_mul' := fun x y => by
              let RA := EJ.functor.obj A
              refine Eq.trans ?_ ((congrArg (fun t => ConcreteCategory.hom
                ((MonObj.mul (X := RA.X)).hom.app (p.op.obj U)) t)
                (hμ RA.X RA.X U x y)).symm.trans ?_)
              · rfl
              · rfl
            map_add' := fun x y => by
              let RA := EJ.functor.obj A
              refine Eq.trans ?_ ((congrArg (fun t => ConcreteCategory.hom
                ((AddMonObj.add (X := RA.X)).hom.app (p.op.obj U)) t)
                (hμ RA.X RA.X U x y)).symm.trans ?_)
              · rfl
              · rfl })
        (by intros; ext; rfl))
      (by intros; ext; rfl)
  let stdH : H.Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ g.R SQ bR bSQ
  let THstd := @finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) _ _ _ _ _ _ H stdH |>.1
  let bridge :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) _ _ _ _ _ _ H H bH stdH (Iso.refl H)).1
  let compositionComparison : THstd ≅ TR ⋙ TSQ := by
    letI : H.Braided := stdH
    exact finiteProductCommRingObjectTransport.2.2.1
      (Sheaf K (Type w)) (Sheaf J (Type w)) (Dᵒᵖ ⥤ Type w) g.R SQ
  let comparison : T ≅ TR ⋙ TSQ := bridge ≪≫ compositionComparison
  let A := EK.functor
  let B := TR
  let C := EJ.inverse
  let Dfun := EJ.functor
  let Efun := TSQ
  let Ffun := W.inverse
  have iso : (A ⋙ B ⋙ C) ⋙ restrict ≅ A ⋙ T ⋙ Ffun :=
    calc (A ⋙ B ⋙ C) ⋙ restrict
        ≅ (A ⋙ B ⋙ C) ⋙ (Dfun ⋙ Efun ⋙ Ffun) :=
          Functor.isoWhiskerLeft (A ⋙ B ⋙ C) hRestrict
      _ ≅ A ⋙ ((B ⋙ C) ⋙ (Dfun ⋙ Efun ⋙ Ffun)) :=
          Functor.associator A (B ⋙ C) (Dfun ⋙ Efun ⋙ Ffun)
      _ ≅ A ⋙ (((B ⋙ C) ⋙ Dfun) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            ((Functor.associator (B ⋙ C) Dfun (Efun ⋙ Ffun)).symm)
      _ ≅ A ⋙ ((B ⋙ (C ⋙ Dfun)) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.associator B C Dfun) (Efun ⋙ Ffun))
      _ ≅ A ⋙ ((B ⋙ 𝟭 _) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.isoWhiskerLeft B EJ.counitIso) (Efun ⋙ Ffun))
      _ ≅ A ⋙ (B ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.rightUnitor B) (Efun ⋙ Ffun))
      _ ≅ A ⋙ ((B ⋙ Efun) ⋙ Ffun) :=
          Functor.isoWhiskerLeft A ((Functor.associator B Efun Ffun).symm)
      _ ≅ A ⋙ (T ⋙ Ffun) :=
          Functor.isoWhiskerLeft A (Functor.isoWhiskerRight comparison.symm Ffun)
  refine ⟨?_⟩
  change (A ⋙ B ⋙ C) ⋙ restrict ≅ A ⋙ T ⋙ Ffun
  exact iso

set_option backward.isDefEq.respectTransparency false in
/-- Explicit iso form of `bigFlatRingBridgeLeft` (same construction; not wrapped in
`Nonempty`). -/
@[no_expose]
noncomputable def bigFlatRingBridgeLeftIso
    {C E D : Type w} [SmallCategory C] [SmallCategory E] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology E}
    (g : GeometricMorphism J K) (p : D ⥤ C) :
    let H := g.R ⋙ sheafToPresheaf J (Type w) ⋙
      (Functor.whiskeringLeft _ _ (Type w)).obj p.op
    letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts H := by dsimp [H]; infer_instance
    letI : H.Braided := Functor.Braided.ofChosenFiniteProducts H
    let T := (finiteProductCommRingObjectTransport.1 _ _ H).1
    (Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{w} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op) ≅
          (Sheaf.sheafCommRingEquivCommRingObj.{w, w} K).functor ⋙ T ⋙
            (presheafCommRingEquiv (D := D)).inverse := by
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : MonoidalCategory (Dᵒᵖ ⥤ Type w) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  letI : @BraidedCategory (Dᵒᵖ ⥤ Type w) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts g.R := inferInstance
  let bR : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  letI : g.R.Braided := bR
  let SQ := sheafToPresheaf J (Type w) ⋙
    (Functor.whiskeringLeft _ _ (Type w)).obj p.op
  have hSQ : PreservesFiniteProducts SQ := by
    letI : PreservesFiniteProducts (sheafToPresheaf J (Type w)) := inferInstance
    letI : PreservesFiniteProducts
        ((Functor.whiskeringLeft _ _ (Type w)).obj p.op) := inferInstance
    infer_instance
  letI := hSQ
  let bSQ : SQ.Braided := Functor.Braided.ofChosenFiniteProducts SQ
  letI : SQ.Braided := bSQ
  letI : SQ.Monoidal := bSQ.toMonoidal
  let H := g.R ⋙ SQ
  have hH : PreservesFiniteProducts H := by dsimp [H]; infer_instance
  letI := hH
  let bH : H.Braided := Functor.Braided.ofChosenFiniteProducts H
  letI : H.Braided := bH
  let EK := Sheaf.sheafCommRingEquivCommRingObj.{w, w} K
  let EJ := Sheaf.sheafCommRingEquivCommRingObj.{w, w} J
  let TR := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf J (Type w)) g.R).1
  let TSQ := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Dᵒᵖ ⥤ Type w) SQ).1
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) H).1
  let W := presheafCommRingEquiv (D := D)
  have hμ : ∀ (X Y : Sheaf J (Type w)) (U : Dᵒᵖ)
      (x : (SQ.obj X).obj U) (y : (SQ.obj Y).obj U),
      (Functor.LaxMonoidal.μ SQ X Y).app U (x, y) = (x, y) := by
    intro X Y U x y
    have hfst : (SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U =
        SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      rfl
    have hsnd : (SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U =
        SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      rfl
    have hfst' : (Functor.LaxMonoidal.μ SQ X Y).app U ≫
        SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) =
          SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U)
          = (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            (SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U := by rw [hfst]
        _ = (Functor.LaxMonoidal.μ SQ X Y ≫
            SQ.map (SemiCartesianMonoidalCategory.fst X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.fst (SQ.obj X) (SQ.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_fst SQ X Y) U
        _ = SemiCartesianMonoidalCategory.fst ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := rfl
    have hsnd' : (Functor.LaxMonoidal.μ SQ X Y).app U ≫
        SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) =
          SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := by
      calc (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U)
          = (Functor.LaxMonoidal.μ SQ X Y).app U ≫
            (SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U := by rw [hsnd]
        _ = (Functor.LaxMonoidal.μ SQ X Y ≫
            SQ.map (SemiCartesianMonoidalCategory.snd X Y)).app U := (NatTrans.comp_app _ _ _).symm
        _ = (SemiCartesianMonoidalCategory.snd (SQ.obj X) (SQ.obj Y)).app U :=
            NatTrans.congr_app (Functor.Monoidal.μ_snd SQ X Y) U
        _ = SemiCartesianMonoidalCategory.snd ((SQ.obj X).obj U) ((SQ.obj Y).obj U) := rfl
    have hμ' : (Functor.LaxMonoidal.μ SQ X Y).app U = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hfst'
      · exact hsnd'
    change (Functor.LaxMonoidal.μ SQ X Y).app U (x, y) = (x, y)
    rw [hμ']
    rfl
  let restrict := sheafToPresheaf J CommRingCat.{w} ⋙
    (Functor.whiskeringLeft _ _ _).obj p.op
  let hRestrict : restrict ≅ EJ.functor ⋙ TSQ ⋙ W.inverse :=
    NatIso.ofComponents
      (fun A => NatIso.ofComponents
        (fun U => RingEquiv.toCommRingCatIso
          (R := A.obj.obj (p.op.obj U))
          (S := ((EJ.functor ⋙ TSQ ⋙ W.inverse).obj A).obj U)
          { Equiv.refl (A.obj.obj (p.op.obj U)) with
            map_mul' := fun x y => by
              let RA := EJ.functor.obj A
              refine Eq.trans ?_ ((congrArg (fun t => ConcreteCategory.hom
                ((MonObj.mul (X := RA.X)).hom.app (p.op.obj U)) t)
                (hμ RA.X RA.X U x y)).symm.trans ?_)
              · rfl
              · rfl
            map_add' := fun x y => by
              let RA := EJ.functor.obj A
              refine Eq.trans ?_ ((congrArg (fun t => ConcreteCategory.hom
                ((AddMonObj.add (X := RA.X)).hom.app (p.op.obj U)) t)
                (hμ RA.X RA.X U x y)).symm.trans ?_)
              · rfl
              · rfl })
        (by intros; ext; rfl))
      (by intros; ext; rfl)
  let stdH : H.Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ g.R SQ bR bSQ
  let THstd := @finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) _ _ _ _ _ _ H stdH |>.1
  let bridge :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf K (Type w)) (Dᵒᵖ ⥤ Type w) _ _ _ _ _ _ H H bH stdH (Iso.refl H)).1
  let compositionComparison : THstd ≅ TR ⋙ TSQ := by
    letI : H.Braided := stdH
    exact finiteProductCommRingObjectTransport.2.2.1
      (Sheaf K (Type w)) (Sheaf J (Type w)) (Dᵒᵖ ⥤ Type w) g.R SQ
  let comparison : T ≅ TR ⋙ TSQ := bridge ≪≫ compositionComparison
  let A := EK.functor
  let B := TR
  let C := EJ.inverse
  let Dfun := EJ.functor
  let Efun := TSQ
  let Ffun := W.inverse
  have iso : (A ⋙ B ⋙ C) ⋙ restrict ≅ A ⋙ T ⋙ Ffun :=
    calc (A ⋙ B ⋙ C) ⋙ restrict
        ≅ (A ⋙ B ⋙ C) ⋙ (Dfun ⋙ Efun ⋙ Ffun) :=
          Functor.isoWhiskerLeft (A ⋙ B ⋙ C) hRestrict
      _ ≅ A ⋙ ((B ⋙ C) ⋙ (Dfun ⋙ Efun ⋙ Ffun)) :=
          Functor.associator A (B ⋙ C) (Dfun ⋙ Efun ⋙ Ffun)
      _ ≅ A ⋙ (((B ⋙ C) ⋙ Dfun) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            ((Functor.associator (B ⋙ C) Dfun (Efun ⋙ Ffun)).symm)
      _ ≅ A ⋙ ((B ⋙ (C ⋙ Dfun)) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.associator B C Dfun) (Efun ⋙ Ffun))
      _ ≅ A ⋙ ((B ⋙ 𝟭 _) ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.isoWhiskerLeft B EJ.counitIso) (Efun ⋙ Ffun))
      _ ≅ A ⋙ (B ⋙ (Efun ⋙ Ffun)) :=
          Functor.isoWhiskerLeft A
            (Functor.isoWhiskerRight (Functor.rightUnitor B) (Efun ⋙ Ffun))
      _ ≅ A ⋙ ((B ⋙ Efun) ⋙ Ffun) :=
          Functor.isoWhiskerLeft A ((Functor.associator B Efun Ffun).symm)
      _ ≅ A ⋙ (T ⋙ Ffun) :=
          Functor.isoWhiskerLeft A (Functor.isoWhiskerRight comparison.symm Ffun)
  change (A ⋙ B ⋙ C) ⋙ restrict ≅ A ⋙ T ⋙ Ffun
  exact iso

end HodgeAtoms.Stack
