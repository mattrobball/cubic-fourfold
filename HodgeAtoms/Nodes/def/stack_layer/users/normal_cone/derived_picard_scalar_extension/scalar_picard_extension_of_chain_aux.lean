module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_chain_condition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.localized_picard_assignment_of_classes
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_morphism_class_category

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {B : Type*} [Category* B]

/-- Chain representatives which preserve identity, composition and
iso-inverted arrows extend to a localized assignment of representatives. -/
@[blueprint "scalar_picard_extension_of_chain_aux"]
theorem scalarPicard_localizedAssignment_of_chain
    {X D : Type*} [Category* X] [Category* D]
    (H : X → PicardStackDiagram B) (h : ∀ K, (H K).Transition)
    (Q : X ⥤ D) (W : MorphismProperty X) [Q.IsLocalization W]
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hid : ∀ K, (chain (𝟙 K)).IsIsomorphic PicardStackMorphism.id)
    (hcomp : ∀ {K L M} (f : K ⟶ L) (g : L ⟶ M),
      (chain (f ≫ g)).IsIsomorphic ((chain f).comp (chain g)))
    (hequiv : ∀ {K L} (f : K ⟶ L), IsIso (Q.map f) →
      PicardStackDiagram.IsEquivalence (chain f))
    (hW : ∀ {K L} (f : K ⟶ L), W f → IsIso (Q.map f)) :
    ∃ map : PicardStackDiagram.LocalizedMaps H h Q.obj,
      PicardStackDiagram.IsLocalizedAssignment H h Q map chain := by
  let Ecat := Σ P : PicardStackDiagram B, P.Transition
  obtain ⟨c, classOf, class_surj, class_eq, class_id, class_comp⟩ :=
    (PicardStackDiagram.exists_morphismClassCategory (B := B))
  letI : Category Ecat := c
  let cl {K L : X} (a : (H K).Hom (H L) (h K) (h L)) :
      (⟨H K, h K⟩ : Ecat) ⟶ ⟨H L, h L⟩ :=
    @classOf ⟨H K, h K⟩ ⟨H L, h L⟩ a
  let G : X ⥤ Ecat :=
    { obj := fun K => ⟨H K, h K⟩
      map := fun f => cl (chain f)
      map_id := fun K => by
        calc cl (chain (𝟙 K)) = cl PicardStackMorphism.id :=
              (@class_eq ⟨H K, h K⟩ ⟨H K, h K⟩ (chain (𝟙 K))
                PicardStackMorphism.id).2 (hid K)
          _ = 𝟙 _ := class_id _
      map_comp := fun {K L M} (f : K ⟶ L) (g : L ⟶ M) => by
        calc cl (chain (f ≫ g)) = cl ((chain f).comp (chain g)) :=
              (@class_eq ⟨H K, h K⟩ ⟨H M, h M⟩ (chain (f ≫ g))
                ((chain f).comp (chain g))).2 (hcomp f g)
          _ = cl (chain f) ≫ cl (chain g) :=
            @class_comp ⟨H K, h K⟩ ⟨H L, h L⟩ ⟨H M, h M⟩ (chain f) (chain g) }
  have hG : W.IsInvertedBy G := by
    intro K L f hf
    have hQiso : IsIso (Q.map f) := hW f hf
    obtain ⟨b, hbf, hfb⟩ := hequiv f hQiso
    refine ⟨⟨cl b, ?_, ?_⟩⟩
    · calc cl (chain f) ≫ cl b = cl ((chain f).comp b) :=
            (@class_comp ⟨H K, h K⟩ ⟨H L, h L⟩ ⟨H K, h K⟩ (chain f) b).symm
        _ = cl PicardStackMorphism.id :=
            (@class_eq ⟨H K, h K⟩ ⟨H K, h K⟩ ((chain f).comp b)
              PicardStackMorphism.id).2 hbf
        _ = 𝟙 _ := class_id _
    · calc cl b ≫ cl (chain f) = cl (b.comp (chain f)) :=
            (@class_comp ⟨H L, h L⟩ ⟨H K, h K⟩ ⟨H L, h L⟩ b (chain f)).symm
        _ = cl PicardStackMorphism.id :=
            (@class_eq ⟨H L, h L⟩ ⟨H L, h L⟩ (b.comp (chain f))
              PicardStackMorphism.id).2 hfb
        _ = 𝟙 _ := class_id _
  obtain ⟨map, hmap⟩ :=
    PicardStackDiagram.exists_localizedAssignment_of_classes
      (B := B) (X := X) (D := D) (E := Ecat)
      H h Q W G hG (@chain)
      (fun {K L} a => @classOf ⟨H K, h K⟩ ⟨H L, h L⟩ a)
      (fun K L => class_surj (G.obj K) (G.obj L))
      (fun {K L} (a : (H K).Hom (H L) (h K) (h L))
          (b : (H K).Hom (H L) (h K) (h L)) =>
        @class_eq ⟨H K, h K⟩ ⟨H L, h L⟩ a b)
      (fun K => class_id (G.obj K))
      (fun {K L M} (a : (H K).Hom (H L) (h K) (h L))
          (b : (H L).Hom (H M) (h L) (h M)) =>
        @class_comp ⟨H K, h K⟩ ⟨H L, h L⟩ ⟨H M, h M⟩ a b)
      (fun f => rfl)
  exact ⟨map, hmap⟩


/-- The chain comparison of a scalar chain condition gives the quotient
comparison required of extension data. -/
@[blueprint "scalar_picard_chain_quotient_of_condition"]
theorem scalarPicard_chainQuotient_of_condition
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {O : Sheaf J RingCat.{w}}
    {X D : Type*} [Category* X] [Category* D]
    {T : X ⥤ Arrow (SheafOfModules.{w} O)} {Q : X ⥤ D}
    (H : X → PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
    (h : ∀ K, (H K).Transition)
    (η : ∀ K, (((H K).reindex
        (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
    (σ : ScalarComparisonFamily X D T Q H h η)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hchain : ScalarPicardChainCondition X D T Q H h η σ chain)
    {K L : X} (f : K ⟶ L) :
    let d := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)
    let e := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj L)
    ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e),
      IsAdditiveQuotientPushforward J
        (d := d) (e := e) ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) g ∧
      (((chain f).reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).comp
        (η L)).IsIsomorphic ((η K).comp g) := by
  obtain ⟨g, mod, hg, hIso, hmon, -⟩ := hchain.out (f := f)
  refine ⟨g, hg, ?_⟩
  refine ⟨mod, ?_, ?_⟩
  · intro X
    simpa only [] using hIso X
  · intro X
    simpa only [] using hmon X

/-- Extension data assembled from presentations, chain representatives and a
localized assignment. -/
@[blueprint "scalar_picard_extension_data_of_parts"]
theorem scalarPicard_extensionData_of_parts
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
    [HasDerivedCategory (SheafOfModules.{w} O)] :
    letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    ∀ (T : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        Arrow (SheafOfModules.{w} O))
      (Q : CochainComplex (SheafOfModules.{w} O) ℤ ⥤
        DerivedCategory (SheafOfModules.{w} O))
      (H : CochainComplex (SheafOfModules.{w} O) ℤ →
        PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
      (h : ∀ K, (H K).Transition)
      (η : ∀ K, (((H K).reindex
          (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
        (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))
        (PicardStackDiagram.reindexTransition
          (multiplicativeScalarRestrictionSection O.obj).toFunctor (h K))
        (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)))))
      (hcoh : ∀ K, CoherentScalarPicardPresentation (T.obj K) (H K) (h K) (η K))
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
      (hquot : ∀ {K L : CochainComplex (SheafOfModules.{w} O) ℤ} (f : K ⟶ L),
        let d := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj K)
        let e := (SheafOfModules.toSheaf O).mapArrow.obj (T.obj L)
        ∃ g : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
            (quotientPicardRestriction J d) (quotientPicardRestriction J e),
          IsAdditiveQuotientPushforward J (d := d) (e := e)
            ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) g ∧
          (((chain f).reindex
            (multiplicativeScalarRestrictionSection O.obj).toFunctor).comp (η L)).IsIsomorphic
            ((η K).comp g))
      (map : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (hmap : PicardStackDiagram.IsLocalizedAssignment H h Q map chain),
      ∃ E : ScalarPicardExtensionData T Q,
        E.diagram = H ∧ HEq E.transition h ∧ HEq E.comparison η ∧
        HEq (E.map : PicardStackDiagram.LocalizedMaps E.diagram E.transition Q.obj)
          (map : PicardStackDiagram.LocalizedMaps H h Q.obj) ∧
        ∀ {K L} (f : K ⟶ L), HEq (E.chain f) (chain f) := by
  intro T Q H h η hcoh chain hquot map hmap
  let E : ScalarPicardExtensionData T Q :=
    { diagram := H
      transition := h
      comparison := η
      map := map
      chain := @chain
      chain_quotient := by
        intro K L f
        exact hquot f
      scalar := fun K => (hcoh K).presentation
      roofs := hmap }
  exact ⟨E, rfl, HEq.rfl, HEq.rfl, HEq.rfl, fun f => HEq.rfl⟩

end HodgeAtoms.Stack