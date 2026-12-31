module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.comparison_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_equation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.native_mate.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_conormal_mate.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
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



/-- Compatibility on sections of the pulled-back ideal for every marked pair of models. -/
def MarkedChartIdealComparison {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (l' : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    ∀ (D : Over W ⥤ Over V) [D.IsContinuous ((etaleTopology Z.toSchPseudofunctor).over W)
      ((etaleTopology Y.toSchPseudofunctor).over V)]
      (a : D.op ⋙ (R.over V).obj ≅ (S.over W).obj),
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (R.over V)))
      (N : SheafOfModules.{1} (ringCatSheaf (S.over W))) (_b : K.obj M ⟶ N),
    ∀ (_fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M)) → Prop)
      (_fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)) → Prop),
    Prop :=
  fun D _ a M N b fixes fixes' =>
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let Ω := (Scheme.Modules.pullback i).obj i.ker.sheaf
    ∀ (j : sliceChartFunctor hZ W ⋙ D ≅ sliceChartFunctor hY V) (d : A ≅ K ⋙ B),
    (∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (j.hom.app Q).op x) →
    ∀ (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (A.obj M))
      (r' : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (B.obj N)),
    fixes r →
    fixes' r' →
    ∀ (O : U.Opens) (s : Ω.val.obj (op O)),
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map
        (d.hom.app M ≫ B.map b)).val.app (op (AsSmall.equiv.functor.obj O))
          (r.hom.app (op O) (ULift.up s)) = r'.hom.app (op O) (ULift.up s)

abbrev MarkedChartConormalComparison {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (l' : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    ∀ (D : Over W ⥤ Over V) [D.IsContinuous ((etaleTopology Z.toSchPseudofunctor).over W)
      ((etaleTopology Y.toSchPseudofunctor).over V)]
      (a : D.op ⋙ (R.over V).obj ≅ (S.over W).obj),
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (R.over V)))
      (N : SheafOfModules.{1} (ringCatSheaf (S.over W))) (_b : K.obj M ⟶ N),
    ∀ (_fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M)) → Prop)
      (_fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)) → Prop),
    Prop :=
  fun D _ a M N b fixes fixes' =>
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let L := i.conormal
    let Ω := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let lift : uliftModulePresheaf.{1} U.ringCatSheaf.obj Ω.val ⟶
        uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf U.ringCatSheaf.obj).map
          i.conormalObjIsoPullbackKer.inv.val) AddCommGrpCat.uliftFunctor.{1, 0})
        (fun Q a x => congrArg ULift.up ((i.conormalObjIsoPullbackKer.inv.val.app Q).hom.map_smul a x.down))
    MarkedChartIdealComparison i hY hZ l l' hl hl' D a M N b
      (fun r => ∃ u, fixes u ∧ HEq r.hom (lift ≫ u.hom))
      (fun r' => ∃ v, fixes' v ∧ HEq r'.hom (lift ≫ v.hom))

theorem markedChartConormalComparison_of_native {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (l' : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (D : Over W ⥤ Over V) [D.IsContinuous ((etaleTopology Z.toSchPseudofunctor).over W)
      ((etaleTopology Y.toSchPseudofunctor).over V)]
      (a : D.op ⋙ (R.over V).obj ≅ (S.over W).obj),
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (R.over V)))
      (N : SheafOfModules.{1} (ringCatSheaf (S.over W))) (b : K.obj M ⟶ N),
    let L := i.conormal
    ∀ (fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M)) → Prop)
      (fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)) → Prop),
    (∀ (j : sliceChartFunctor hZ W ⋙ D ≅ sliceChartFunctor hY V),
      ∀ (u : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M))
      (v : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)),
      fixes u → fixes' v →
      ∀ (O : U.Opens) (s : L.obj.val.obj (op O)),
      let Q := opens.obj O
      markedChartSectionApply (R := R.over V) (S := S.over W) D a M N b
        (j.hom.app Q) (markedChartModelAt hY l hl L M u O s) =
        markedChartModelAt hZ l' hl' L N v O s) →
    MarkedChartConormalComparison i hY hZ l l' hl hl' D a M N b fixes fixes' := by
  intro V W R S A B tr opens D _ a K M N b L fixes fixes' hn
  exact markedChartConormalMate i hY hZ l l' hl hl' D a M N b fixes fixes' hn

seal structureSheafCommRing StackBigFlatSite.structureSheafAsSmall RingedToposMorphism.ringedInverseDirectAdjunction in
/-- For two marked charts, the direct image mate identifies the marked pullbacks of the defining ideal on every open. -/
@[blueprint "HodgeAtoms.Stack.markedChartCombinedMate"]
theorem markedChartCombinedMate (Z W : MarkedConeSlice X) :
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
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget Z.F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := q') (AsSmall.down : AsSmall.{1} W.F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget W.F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q').base
    ∀ (t : G₂.obj M₁ ≅ M₂)
      (_test : normalSheafChartTests W.F q' hq' ≅ D₂ ⋙ normalSheafChartTests Z.F q hq),
        MarkedNativeFlatSectionTransport Z.F W.F Z.site W.site q q' hq hq' L D₂ a₂ t →
    ∀ (esq : RingedToposMorphism.Iso (w₁.comp g₁) (h.comp w₂))
      (j : (modulePullback S₁ S₂ h).obj B₁ ≅ B₂),
      MarkedChartMateEquation w₁ w₂ h g₁ esq M₁ M₂ (Φ.app M₁ ≪≫ t) j →
    MarkedChartConormalComparison m Z.hM.1 W.hM.1 l l' e e' D₁ a₁ B₁ B₂
      (markedChartComparisonMap Ψ j) fixes₁ fixes₂ := by
  refine @fun U P l l' el el' g s m o d d' r₁ l₁ er₁ el₁ w₁ c₁ r₂ l₂ er₂ el₂ w₂ c₂
    D₁ _ _ a₁ h ε₁ Ψ hh hΨ D₂ _ _ a₂ g₁ ε₂ Φ hg hΦ t test ht esq j hj => ?_
  rw [markedChartComparisonMap_eq]
  have hj := (markedChartMateEquation_iff ..).mp hj
  with_reducible_and_instances
    refine markedChartConormalComparison_of_native (U := U) (P := P)
      (Y := (sl(Z)).X) (Z := (sl(W)).X) m Z.hM.1 W.hM.1 l l' el el' D₁ a₁
      _ _ (Ψ.inv.app _ ≫ j.hom) _ _ ?_
  intro jS
  unfold MarkedNativeFlatSectionTransport at ht
  with_reducible_and_instances
    exact markedChartNativeMate p Z W U P l l' el el' g s m d d'
      r₁ l₁ er₁ el₁ w₁ c₁ r₂ l₂ er₂ el₂ w₂ c₂ D₁ a₁ h ε₁ Ψ hh hΨ
      D₂ a₂ g₁ ε₂ Φ hg hΦ jS t test ht esq j hj

end HodgeAtoms.Stack
