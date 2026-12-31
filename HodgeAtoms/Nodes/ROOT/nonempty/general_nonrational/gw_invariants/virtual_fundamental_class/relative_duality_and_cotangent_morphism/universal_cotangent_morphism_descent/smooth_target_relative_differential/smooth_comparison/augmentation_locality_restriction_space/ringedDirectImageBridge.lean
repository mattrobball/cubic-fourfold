module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoiRing
public import StacksFrontier.CategoryTheory.Sites.SheafPullbackULift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe w w' u₁ v₁ u₂ v₂

section RingedDirectImageBridge

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The project direct image of sheaves of commutative rings `Sheaf.ringedDirectImage gm`
agrees with `Stacks.MorphismOfTopoi.pushforwardRing` of `geometricMorphismToMorphismOfTopoi gm`,
by the identity on underlying sheaves of sets. -/
def ringedDirectImageIsoPushforwardRing
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (gm : GeometricMorphism J K) :
    Sheaf.ringedDirectImage gm ≅
      (geometricMorphismToMorphismOfTopoi gm).pushforwardRing := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts gm.R := inferInstance
  letI : gm.R.Braided := Functor.Braided.ofChosenFiniteProducts gm.R
  let M := geometricMorphismToMorphismOfTopoi gm
  let compIso (O : Sheaf K CommRingCat.{w}) :
      (Sheaf.ringedDirectImage gm).obj O ≅ M.pushforwardRing.obj O := by
    let X := (sheafCompose K (forget CommRingCat.{w})).obj O
    let R := Stacks.SheafOfModules.Tensor.ringSheaf.{w, w, w} O
    let eProd : X ⊗ X ≅ X ⨯ X :=
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X X).conePointUniqueUpToIso
        (limit.isLimit (pair X X))
    have heProd_fst : eProd.hom ≫ Limits.prod.fst = fst X X :=
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X X).conePointUniqueUpToIso_hom_comp
        (limit.isLimit (pair X X)) ⟨WalkingPair.left⟩
    have heProd_snd : eProd.hom ≫ Limits.prod.snd = snd X X :=
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct X X).conePointUniqueUpToIso_hom_comp
        (limit.isLimit (pair X X)) ⟨WalkingPair.right⟩
    have hprod : ∀ (U : Cᵒᵖ) (x y : (gm.R.obj X).obj.obj U),
        (gm.R.map eProd.hom).hom.app U ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y)) =
          Stacks.CategoryTheory.Functor.prodObjMk
            (P := gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U) x y := by
      intro U x y
      apply Stacks.CategoryTheory.Functor.prodObjMk_ext
        (P := gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U)
      · refine Eq.trans ?_
          (Stacks.CategoryTheory.Functor.map_fst_prodObjMk
            (P := gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U) x y).symm
        change (gm.R.map eProd.hom ≫ gm.R.map Limits.prod.fst).hom.app U
            ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y)) = x
        rw [← gm.R.map_comp, heProd_fst]
        exact ConcreteCategory.congr_hom (CC := fun T ↦ T)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst gm.R X X)) U)
          (x, y)
      · refine Eq.trans ?_
          (Stacks.CategoryTheory.Functor.map_snd_prodObjMk
            (P := gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U) x y).symm
        change (gm.R.map eProd.hom ≫ gm.R.map Limits.prod.snd).hom.app U
            ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y)) = y
        rw [← gm.R.map_comp, heProd_snd]
        exact ConcreteCategory.congr_hom (CC := fun T ↦ T)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd gm.R X X)) U)
          (x, y)
    have heProd_app : ∀ (V : Dᵒᵖ) (p : X.obj.obj V × X.obj.obj V),
        eProd.hom.hom.app V p =
          Stacks.CategoryTheory.Functor.prodObjMk
            (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V) (A := X) (B := X) p.1 p.2 := by
      intro V p
      refine Stacks.CategoryTheory.Functor.prodObjMk_ext
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V) (A := X) (B := X) ?_ ?_
      · refine Eq.trans ?_
          (Stacks.CategoryTheory.Functor.map_fst_prodObjMk
            (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V) (A := X) (B := X) p.1 p.2).symm
        exact ConcreteCategory.congr_hom (CC := fun T ↦ T)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom heProd_fst) V) p
      · refine Eq.trans ?_
          (Stacks.CategoryTheory.Functor.map_snd_prodObjMk
            (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V) (A := X) (B := X) p.1 p.2).symm
        exact ConcreteCategory.congr_hom (CC := fun T ↦ T)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom heProd_snd) V) p
    have haddHom : (AddMonObj.add (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X)) =
        eProd.hom ≫ Stacks.CategoryTheory.Sheaf.ringAddHom R := by
      apply Sheaf.hom_ext
      ext V p
      change (show O.obj.obj V from p.1) + (show O.obj.obj V from p.2) =
        (Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V).map
          (Stacks.CategoryTheory.Sheaf.ringAddHom R) (eProd.hom.hom.app V p)
      rw [heProd_app V p]
      exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom R V p.1 p.2).symm
    have hmulHom : (MonObj.mul (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X)) =
        eProd.hom ≫ Stacks.CategoryTheory.Sheaf.ringMulHom R := by
      apply Sheaf.hom_ext
      ext V p
      change (show O.obj.obj V from p.1) * (show O.obj.obj V from p.2) =
        (Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} K V).map
          (Stacks.CategoryTheory.Sheaf.ringMulHom R) (eProd.hom.hom.app V p)
      rw [heProd_app V p]
      exact (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom R V p.1 p.2).symm
    let appIso (U : Cᵒᵖ) :
        ((Sheaf.ringedDirectImage gm).obj O).obj.obj U ≅ (M.pushforwardRing.obj O).obj.obj U :=
      RingEquiv.toCommRingCatIso
        (R := ((Sheaf.ringedDirectImage gm).obj O).obj.obj U)
        (S := (M.pushforwardRing.obj O).obj.obj U)
        { Equiv.refl ((gm.R.obj X).obj.obj U) with
          map_mul' := fun x y => by
            change (gm.R.map (MonObj.mul (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X))).hom.app U
                ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y)) =
              Stacks.CategoryTheory.Sheaf.ringMulObj R
                (gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U) x y
            have hm : gm.R.map (MonObj.mul (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X)) =
                gm.R.map eProd.hom ≫ gm.R.map (Stacks.CategoryTheory.Sheaf.ringMulHom R) :=
              (congrArg gm.R.map hmulHom).trans (gm.R.map_comp _ _)
            exact (congrArg (fun k => k.hom.app U ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y))) hm).trans
              (congrArg ((gm.R.map (Stacks.CategoryTheory.Sheaf.ringMulHom R)).hom.app U) (hprod U x y))
          map_add' := fun x y => by
            change (gm.R.map (AddMonObj.add (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X))).hom.app U
                ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y)) =
              Stacks.CategoryTheory.Sheaf.ringAddObj R
                (gm.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor.{w, w, w} J U) x y
            have ha : gm.R.map (AddMonObj.add (X := ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj O).X)) =
                gm.R.map eProd.hom ≫ gm.R.map (Stacks.CategoryTheory.Sheaf.ringAddHom R) :=
              (congrArg gm.R.map haddHom).trans (gm.R.map_comp _ _)
            exact (congrArg (fun k => k.hom.app U ((Functor.LaxMonoidal.μ gm.R X X).hom.app U (x, y))) ha).trans
              (congrArg ((gm.R.map (Stacks.CategoryTheory.Sheaf.ringAddHom R)).hom.app U) (hprod U x y)) }
    exact ObjectProperty.isoMk _ (NatIso.ofComponents appIso (fun {U V} g => by
      apply CommRingCat.hom_ext
      refine RingHom.ext fun x => rfl))
  exact NatIso.ofComponents compIso (fun {O₁ O₂} f => by
    apply (sheafCompose J (forget CommRingCat.{w})).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have h1 : (sheafCompose J (forget CommRingCat.{w})).map (compIso O₁).hom = 𝟙 _ := rfl
    have h2 : (sheafCompose J (forget CommRingCat.{w})).map (compIso O₂).hom = 𝟙 _ := rfl
    have hL : (sheafCompose J (forget CommRingCat.{w})).map ((Sheaf.ringedDirectImage gm).map f) =
        gm.R.map ((sheafCompose K (forget CommRingCat.{w})).map f) := rfl
    have hR : (sheafCompose J (forget CommRingCat.{w})).map (M.pushforwardRing.map f) =
        gm.R.map ((sheafCompose K (forget CommRingCat.{w})).map f) :=
      Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap J gm.R f
    rw [h1, h2, hL, hR]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- On underlying sheaves of sets, `ringedDirectImageIsoPushforwardRing` is the identity. -/
theorem ringedDirectImageIsoPushforwardRing_forget
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (gm : GeometricMorphism J K) (O : Sheaf K CommRingCat.{w}) :
    (sheafCompose J (forget CommRingCat.{w})).map
        ((ringedDirectImageIsoPushforwardRing gm).hom.app O) =
      𝟙 (gm.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj O)) := by
  apply Sheaf.hom_ext
  ext U x
  rfl

end RingedDirectImageBridge

/-- Unit compatibility of `Stacks.CategoryTheory.Functor.sheafPullbackULiftIso`:
the adjunction unit in the lifted universe followed by pushforward of the inverse comparison
is the universe lift of the adjunction unit in the smaller universe. -/
theorem sheafPullbackULiftIso_unit
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K]
    [J.HasSheafCompose uliftFunctor.{w', w}] [K.HasSheafCompose uliftFunctor.{w', w}]
    [HasWeakSheafify K (Type w)] [HasWeakSheafify K (Type (max w w'))]
    [K.PreservesSheafification uliftFunctor.{w', w}]
    [∀ F : Cᵒᵖ ⥤ Type w, G.op.HasPointwiseLeftKanExtension F]
    [∀ F : Cᵒᵖ ⥤ Type (max w w'), G.op.HasLeftKanExtension F]
    (A : Sheaf J (Type w)) :
    (G.sheafAdjunctionContinuous (Type (max w w')) J K).unit.app
        ((sheafCompose J uliftFunctor.{w', w}).obj A) ≫
      (G.sheafPushforwardContinuous (Type (max w w')) J K).map
        ((Stacks.CategoryTheory.Functor.sheafPullbackULiftIso.{w, w'} G J K).inv.app A) =
      (sheafCompose J uliftFunctor.{w', w}).map
        ((G.sheafAdjunctionContinuous (Type w) J K).unit.app A) := by
  let US := sheafCompose J uliftFunctor.{w', w}
  let UX := sheafCompose K uliftFunctor.{w', w}
  let adjU := G.sheafAdjunctionContinuous (Type w) J K
  let adjUp := G.sheafAdjunctionContinuous (Type (max w w')) J K
  let adjConstrU := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (Type w) J K
  let adjConstrUp := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G (Type (max w w')) J K
  let isoConstrU := Functor.sheafPullbackConstruction.sheafPullbackIso G (Type w) J K
  let isoConstrUp := Functor.sheafPullbackConstruction.sheafPullbackIso G (Type (max w w')) J K
  have huUp : adjUp.unit.app (US.obj A) ≫
      (G.sheafPushforwardContinuous (Type (max w w')) J K).map (isoConstrUp.hom.app (US.obj A)) =
      adjConstrUp.unit.app (US.obj A) :=
    congrArg (fun t => t.app (US.obj A)) (Adjunction.unit_leftAdjointUniq_hom adjUp adjConstrUp)
  have huU : adjConstrU.unit.app A ≫
      (G.sheafPushforwardContinuous (Type w) J K).map (isoConstrU.inv.app A) =
      adjU.unit.app A := by
    have h := congrArg (fun t => t.app A) (Adjunction.unit_leftAdjointUniq_hom adjU adjConstrU)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
    rw [← h, Category.assoc, ← CategoryTheory.Functor.map_comp]
    dsimp only [isoConstrU, Functor.sheafPullbackConstruction.sheafPullbackIso]
    rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hinv : (Stacks.CategoryTheory.Functor.sheafPullbackULiftIso.{w, w'} G J K).inv.app A =
      isoConstrUp.hom.app (US.obj A) ≫
      ((presheafToSheaf K (Type (max w w'))).map
        ((uliftFunctor.{w', w}.lanCompIsoOfPreserves G.op).inv.app A.obj) ≫
      (Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
        (G.op.leftKanExtension A.obj) ≫
      UX.map (isoConstrU.inv.app A)) := rfl
  rw [hinv, CategoryTheory.Functor.map_comp, ← Category.assoc, huUp]
  rw [← huU, US.map_comp]
  apply Sheaf.hom_ext
  have hL_eq : ((adjConstrUp.unit.app (US.obj A) ≫
      (G.sheafPushforwardContinuous (Type (max w w')) J K).map
        ((presheafToSheaf K (Type (max w w'))).map
            ((uliftFunctor.{w', w}.lanCompIsoOfPreserves G.op).inv.app A.obj) ≫
          (Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
            (G.op.leftKanExtension A.obj) ≫
          UX.map (isoConstrU.inv.app A))).hom) =
      ((G.op.leftKanExtensionUnit (A.obj ⋙ uliftFunctor.{w', w}) ≫
        Functor.whiskerLeft G.op (toSheafify K (G.op.leftKanExtension (A.obj ⋙ uliftFunctor.{w', w})))) ≫
        Functor.whiskerLeft G.op
          ((presheafToSheaf K (Type (max w w'))).map
            (uliftFunctor.{w', w}.leftKanExtensionCompIsoOfPreserves A.obj G.op).inv).hom ≫
        Functor.whiskerLeft G.op
          ((Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
            (G.op.leftKanExtension A.obj)).hom) ≫
      Functor.whiskerLeft G.op (Functor.whiskerRight (isoConstrU.inv.app A).hom uliftFunctor.{w', w}) := by
    ext X x
    rfl
  refine hL_eq.trans ?_
  have hR_eq : (US.map (adjConstrU.unit.app A) ≫
      US.map ((G.sheafPushforwardContinuous (Type w) J K).map (isoConstrU.inv.app A))).hom =
      Functor.whiskerRight (G.op.leftKanExtensionUnit A.obj ≫
        Functor.whiskerLeft G.op (toSheafify K (G.op.leftKanExtension A.obj))) uliftFunctor.{w', w} ≫
      Functor.whiskerLeft G.op (Functor.whiskerRight (isoConstrU.inv.app A).hom uliftFunctor.{w', w}) := by
    ext X x
    rfl
  refine Eq.trans ?_ hR_eq.symm
  congr 1
  have hnatLan : toSheafify K (G.op.leftKanExtension (A.obj ⋙ uliftFunctor.{w', w})) ≫
      ((presheafToSheaf K (Type (max w w'))).map
        (uliftFunctor.{w', w}.leftKanExtensionCompIsoOfPreserves A.obj G.op).inv).hom =
      (uliftFunctor.{w', w}.leftKanExtensionCompIsoOfPreserves A.obj G.op).inv ≫
        toSheafify K (G.op.leftKanExtension A.obj ⋙ uliftFunctor.{w', w}) :=
    ((sheafificationAdjunction K (Type (max w w'))).unit.naturality _).symm
  have hshULift : toSheafify K (G.op.leftKanExtension A.obj ⋙ uliftFunctor.{w', w}) ≫
      ((Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
        (G.op.leftKanExtension A.obj)).hom =
      Functor.whiskerRight (toSheafify K (G.op.leftKanExtension A.obj)) uliftFunctor.{w', w} := by
    dsimp only [Stacks.CategoryTheory.Functor.presheafToSheafULiftIso,
      Stacks.CategoryTheory.Functor.sheafComposeULiftIso,
      presheafToSheafCompComposeAndSheafifyIso]
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, asIso_hom, toPresheafToSheafCompComposeAndSheafify_app]
    have h1 : toSheafify K (G.op.leftKanExtension A.obj ⋙ uliftFunctor.{w', w}) ≫
        ((presheafToSheaf K (Type (max w w'))).map
          (Functor.whiskerRight (toSheafify K (G.op.leftKanExtension A.obj))
            uliftFunctor.{w', w})).hom =
        Functor.whiskerRight (toSheafify K (G.op.leftKanExtension A.obj)) uliftFunctor.{w', w} ≫
          toSheafify K (UX.obj ((presheafToSheaf K (Type w)).obj (G.op.leftKanExtension A.obj))).obj :=
      ((sheafificationAdjunction K (Type (max w w'))).unit.naturality
        (Functor.whiskerRight (toSheafify K (G.op.leftKanExtension A.obj))
          uliftFunctor.{w', w})).symm
    rw [← Category.assoc]
    change (toSheafify K _ ≫ ((presheafToSheaf K (Type (max w w'))).map
      (Functor.whiskerRight (toSheafify K (G.op.leftKanExtension A.obj))
        uliftFunctor.{w', w})).hom) ≫ _ = _
    rw [h1, Category.assoc]
    have h2 : toSheafify K (UX.obj ((presheafToSheaf K (Type w)).obj
        (G.op.leftKanExtension A.obj))).obj ≫
        ((asIso (sheafificationAdjunction K (Type (max w w'))).counit).hom.app
          (UX.obj ((presheafToSheaf K (Type w)).obj (G.op.leftKanExtension A.obj)))).hom =
        𝟙 _ :=
      (sheafificationAdjunction K (Type (max w w'))).right_triangle_components
        (UX.obj ((presheafToSheaf K (Type w)).obj (G.op.leftKanExtension A.obj)))
    exact (congrArg (Functor.whiskerRight _ _ ≫ ·) h2).trans (Category.comp_id _)
  have hcomb : Functor.whiskerLeft G.op
      (toSheafify K (G.op.leftKanExtension (A.obj ⋙ uliftFunctor.{w', w}))) ≫
      (Functor.whiskerLeft G.op
        ((presheafToSheaf K (Type (max w w'))).map
          (uliftFunctor.{w', w}.leftKanExtensionCompIsoOfPreserves A.obj G.op).inv).hom ≫
      Functor.whiskerLeft G.op
        ((Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
          (G.op.leftKanExtension A.obj)).hom) =
      Functor.whiskerLeft G.op
        ((toSheafify K (G.op.leftKanExtension (A.obj ⋙ uliftFunctor.{w', w})) ≫
          ((presheafToSheaf K (Type (max w w'))).map
            (uliftFunctor.{w', w}.leftKanExtensionCompIsoOfPreserves A.obj G.op).inv).hom) ≫
          ((Stacks.CategoryTheory.Functor.presheafToSheafULiftIso.{w, w'} K).inv.app
            (G.op.leftKanExtension A.obj)).hom) := by
    ext X x
    rfl
  rw [Category.assoc, hcomb, hnatLan, Category.assoc, hshULift, Functor.whiskerLeft_comp,
    ← Category.assoc, Functor.leftKanExtensionCompIsoOfPreserves_inv_fac]
  ext X x
  rfl

end HodgeAtoms.Stack
