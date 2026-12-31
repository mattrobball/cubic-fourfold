module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.native_section.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

local notation "chartOf(" Z "," p ")" =>
  RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left)
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
open CategoryTheory.Sheaf CategoryTheory.Limits HodgeAtoms.SchemeEtaleZariski
attribute [local implicit_reducible] StackOver.ofSlice StackOver.toOver
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option synthInstance.maxSize 512



/-- Evaluate a map out of a reindexed sheaf after restriction along
an arrow in the source site. -/
noncomputable abbrev markedChartSectionApply
    {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {I : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf I CommRingCat.{1}}
    (F : D ⥤ C) [F.IsContinuous I J] (a : F.op ⋙ R.obj ≅ S.obj)
    (M : SheafOfModules.{1} (ringCatSheaf R)) (N : SheafOfModules.{1} (ringCatSheaf S))
    (b : (SheafOfModules.pushforward.{1} (F := F) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩).obj M ⟶ N)
    {x : C} {y : D} (f : F.obj y ⟶ x) (v : M.val.obj (op x)) :
    N.val.obj (op y) :=
  b.val.app (op y) (M.val.map f.op v)

/-- Value of a chart model at a section of the original module on an open. -/
noncomputable abbrev markedChartModelAt {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    {U : Scheme.{0}} (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l) (L : QuasicoherentSheaf U) :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,e⟩
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing Y.toSchPseudofunctor).over V)))
      (u : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf U ((normalChartSliceModules hY V).obj M))
      (O : U.Opens), L.obj.val.obj (op O) →
      M.val.obj (op ((sliceChartFunctor hY V).obj (opens.obj O))) :=
  fun M u O v => markedChartOpenValue hY l e M O (u.hom.app (op O) (ULift.up v))

seal structureSheafCommRing StackBigFlatSite.structureSheafAsSmall RingedToposMorphism.ringedInverseDirectAdjunction in
/-- For two marked charts, the direct image mate identifies native conormal sections on every open. -/
theorem markedChartNativeMate (Z W : MarkedConeSlice X) :
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left),
    let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
    let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let q' : C(W) := ((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj E'
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hq' : (AsSmall.down.obj q').base.left = U :=
      (E'.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let R₁ := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
    let R₂ := structureSheafCommRing (sl(W)).X.toSchPseudofunctor
    let X₁ : AlgebraicSpaceEtaleObject (sl(Z)).X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,e⟩
    let X₂ : AlgebraicSpaceEtaleObject (sl(W)).X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',e'⟩
    let S₁ := R₁.over X₁
    let S₂ := R₂.over X₂
    let T₁ := ringF(Z).over q
    let T₂ := ringF(W).over q'
    let J₁ := (etaleTopology (sl(Z)).X.toSchPseudofunctor).over X₁
    let J₂ := (etaleTopology (sl(W)).X.toSchPseudofunctor).over X₂
    let K₁ := J(Z).over q
    let K₂ := J(W).over q'
    letI : J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify J₁ AddCommGrpCat.{1} := inferInstance
    letI : J₁.WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasSheafify J₂ AddCommGrpCat.{1} := inferInstance
    letI : J₂.WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify K₁ AddCommGrpCat.{1} := inferInstance
    letI : K₁.WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    letI : K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    letI : HasWeakSheafify K₂ AddCommGrpCat.{1} := inferInstance
    letI : K₂.WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let A₁ := flatSlice_vectorModuleRealization Z.F Z.site q
    let A₂ := flatSlice_vectorModuleRealization W.F W.site q'
    let L := m.conormal
    let F₁ : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T₁) := hq ▸ A₁.choose_spec.choose
    let M₁ := F₁.obj L
    let F₂ : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T₂) := hq' ▸ A₂.choose_spec.choose
    let M₂ := F₂.obj L
    ∀ (r₁ : RingedToposMorphism R₁ S₁) (l₁ : RingedToposMorphism ringF(Z) T₁)
      (er₁ : r₁.geometric.L ≅ (etaleTopology (sl(Z)).X.toSchPseudofunctor).overPullback (Type 1) X₁)
      (el₁ : l₁.geometric.L ≅ J(Z).overPullback (Type 1) q)
      (w₁ : RingedToposMorphism S₁ T₁)
      (c₁ : RingedToposMorphism.Iso (r₁.comp w₁) (topos(Z).comp l₁)),
    let B₁ := (moduleDirectImage w₁).obj M₁
    let fixes₁ := isChartFlatModuleModel Z.F Z.hF Z.hStk Z.site Z.hM.1 c L topos(Z)
      (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site Z.hM.1).choose r₁ l₁ w₁ c₁ er₁ el₁ hq M₁ rfl
    ∀ (r₂ : RingedToposMorphism R₂ S₂) (l₂ : RingedToposMorphism ringF(W) T₂)
      (er₂ : r₂.geometric.L ≅ (etaleTopology (sl(W)).X.toSchPseudofunctor).overPullback (Type 1) X₂)
      (el₂ : l₂.geometric.L ≅ J(W).overPullback (Type 1) q')
      (w₂ : RingedToposMorphism S₂ T₂)
      (c₂ : RingedToposMorphism.Iso (r₂.comp w₂) (topos(W).comp l₂)),
    let B₂ := (moduleDirectImage w₂).obj M₂
    let fixes₂ := isChartFlatModuleModel W.F W.hF W.hStk W.site W.hM.1 c' L topos(W)
      (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site W.hM.1).choose r₂ l₂ w₂ c₂ er₂ el₂ hq' M₂ rfl
    ∀ (D₁ : Over X₂ ⥤ Over X₁) [D₁.IsContinuous J₂ J₁] [D₁.IsCocontinuous J₂ J₁]
      (a₁ : D₁.op ⋙ S₁.obj ≅ S₂.obj)
      (h : RingedToposMorphism S₁ S₂) (ε₁ : h.geometric.L ≅ D₁.sheafPushforwardContinuous (Type 1) J₂ J₁),
    let G₁ := SheafOfModules.pushforward.{1} (F := D₁) (R := ringCatSheaf S₁) (S := ringCatSheaf S₂)
      ⟨Functor.whiskerRight a₁.inv (forget₂ CommRingCat RingCat.{1})⟩
    let U₁ := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose J₁ (forget AddCommGrpCat.{1})
    ∀ Ψ : modulePullback S₁ S₂ h ≅ G₁,
      (∀ V z, h.structureMap.hom.app V z =
        a₁.hom.app V ((ε₁.hom.app ((sheafCompose J₁ (forget CommRingCat.{1})).obj S₁)).hom.app V z)) →
      (∀ (adj : modulePullback S₁ S₂ h ⊣ moduleDirectImage h),
        adj = modulePullbackDirectImageAdjunction _ _ h → ∀ M,
        HEq (U₁.map (adj.homEquiv M (G₁.obj M) (Ψ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying h)).hom.app (G₁.obj M))
          (h.geometric.adj.homEquiv (U₁.obj M) _ (ε₁.hom.app (U₁.obj M)))) →
    ∀ (D₂ : Over q' ⥤ Over q) [D₂.IsContinuous K₂ K₁] [D₂.IsCocontinuous K₂ K₁]
      (a₂ : D₂.op ⋙ T₁.obj ≅ T₂.obj)
      (g₁ : RingedToposMorphism T₁ T₂) (ε₂ : g₁.geometric.L ≅ D₂.sheafPushforwardContinuous (Type 1) K₂ K₁),
    let G₂ := SheafOfModules.pushforward.{1} (F := D₂) (R := ringCatSheaf T₁) (S := ringCatSheaf T₂)
      ⟨Functor.whiskerRight a₂.inv (forget₂ CommRingCat RingCat.{1})⟩
    let U₂ := SheafOfModules.toSheaf (ringCatSheaf T₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{1})
    ∀ Φ : modulePullback T₁ T₂ g₁ ≅ G₂,
      (∀ V z, g₁.structureMap.hom.app V z =
        a₂.hom.app V ((ε₂.hom.app ((sheafCompose K₁ (forget CommRingCat.{1})).obj T₁)).hom.app V z)) →
      (∀ (adj : modulePullback T₁ T₂ g₁ ⊣ moduleDirectImage g₁),
        adj = modulePullbackDirectImageAdjunction _ _ g₁ → ∀ M,
        HEq (U₂.map (adj.homEquiv M (G₂.obj M) (Φ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying g₁)).hom.app (G₂.obj M))
          (g₁.geometric.adj.homEquiv (U₂.obj M) _ (ε₂.hom.app (U₂.obj M)))) →
    ∀ (jS : sliceChartFunctor W.hM.1 X₂ ⋙ D₁ ≅ sliceChartFunctor Z.hM.1 X₁),
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget Z.F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := q') (AsSmall.down : AsSmall.{1} W.F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget W.F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q').base
    ∀ (t : G₂.obj M₁ ≅ M₂)
      (test : normalSheafChartTests W.F q' hq' ≅ D₂ ⋙ normalSheafChartTests Z.F q hq),
        (∀ (V : Over q') (Y : Over q) (f : D₂.obj V ≅ Y) (W : U.Opens)
            (o : IsOpenImmersion (P₀.obj Y).hom) (h : HEq (P₀.obj Y).hom.opensRange W)
            (u : IsOpenImmersion (Q₀.obj V).hom) (k : HEq (Q₀.obj V).hom.opensRange W)
            (s : L.obj.val.obj (op W)) (x : M₁.val.obj (op Y)) (y : M₂.val.obj (op V)),
          (A₁.choose_spec.choose_spec.2.choose.hom.app (hq.symm ▸ L)).app (op Y)
            ((eqToHom (congrArg (fun T => T.val.obj (op Y))
              (chartTransportModuleObj hq A₁.choose_spec.choose L))) x) =
              ULift.up (chartNativeFlatOpenSection hq (P₀.obj Y) L W o h s) →
          (A₂.choose_spec.choose_spec.2.choose.hom.app (hq'.symm ▸ L)).app (op V)
            ((eqToHom (congrArg (fun T => T.val.obj (op V))
              (chartTransportModuleObj hq' A₂.choose_spec.choose L))) y) =
              ULift.up (chartNativeFlatOpenSection hq' (Q₀.obj V) L W u k s) →
          t.hom.val.app (op V) (M₁.val.map f.hom.op x) = y) →
    ∀ (esq : RingedToposMorphism.Iso (w₁.comp g₁) (h.comp w₂))
      (j : (modulePullback S₁ S₂ h).obj B₁ ≅ B₂),
      (modulePullbackCompIso w₁ g₁).inv.app B₁ ≫ (modulePullbackTwoIso esq).hom.app B₁ ≫
          (modulePullbackCompIso h w₂).hom.app B₁ ≫ (modulePullback _ _ w₂).map j.hom ≫
            (modulePullbackDirectImageAdjunction _ _ w₂).counit.app M₂ =
          (modulePullback _ _ g₁).map ((modulePullbackDirectImageAdjunction _ _ w₁).counit.app M₁) ≫
            (Φ.app M₁ ≪≫ t).hom →
    ∀ (u₁ : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U ((normalChartSliceModules Z.hM.1 X₁).obj B₁))
      (u₂ : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U ((normalChartSliceModules W.hM.1 X₂).obj B₂)),
    fixes₁ u₁ → fixes₂ u₂ →
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (O : U.Opens) (s : L.obj.val.obj (op O)),
      let Q := opens.obj O
      markedChartSectionApply (R := S₁) (S := S₂) D₁ a₁ B₁ B₂ (Ψ.inv.app B₁ ≫ j.hom)
        (jS.hom.app Q) (markedChartModelAt Z.hM.1 l e L B₁ u₁ O s) =
        markedChartModelAt W.hM.1 l' e' L B₂ u₂ O s := by
  intro U P l l' el el' g s m o d d' c c' _ _ E E' q q' hq hq' R₁ R₂ X₁ X₂ S₁ S₂ T₁ T₂ J₁ J₂ K₁ K₂ A₁ A₂ L F₁ M₁ F₂ M₂
    r₁ l₁ er₁ el₁ w₁ c₁ B₁ fixes₁ r₂ l₂ er₂ el₂ w₂ c₂ B₂ fixes₂
    D₁ _ _ a₁ h ε₁ G₁ U₁ Ψ hh hΨ D₂ _ _ a₂ g₁ ε₂ G₂ U₂ Φ hg hΦ jS P₀ Q₀ t test ht esq j hj
    u₁ u₂ hu₁ hu₂ tr opens O v Q
  let := fun t : Over (Spec (CommRingCat.of k)) => Z.hF (op t)
  let := fun t : Over (Spec (CommRingCat.of k)) => W.hF (op t)
  let Xq := (sliceChartFunctor Z.hM.1 X₁).obj Q
  let Yq := (sliceChartFunctor W.hM.1 X₂).obj Q
  let jQ : D₁.obj Yq ⟶ Xq := jS.hom.app Q
  let x₁ := markedChartModelAt Z.hM.1 l el L B₁ u₁ O v
  let x₂ := markedChartModelAt W.hM.1 l' el' L B₂ u₂ O v
  with_reducible_and_instances
    exact markedChartIsoMateValue (R := S₁) (R' := S₂) (J := J₁) (J' := J₂) Z.F W.F Z.site W.site q q' hq hq' D₂ L w₁ w₂ h g₁ esq D₁ a₂ a₁ ε₂ ε₁ Φ Ψ hg hh
      hΦ hΨ t test ht j.hom hj Xq Yq jQ O v x₁ x₂
      (markedNativeSectionWitness p Z U P l el g s m d r₁ l₁ er₁ el₁ w₁ c₁ u₁ hu₁ O v)
      (markedNativeSectionWitness p W U P l' el' g s m d' r₂ l₂ er₂ el₂ w₂ c₂ u₂ hu₂ O v)
end HodgeAtoms.Stack
