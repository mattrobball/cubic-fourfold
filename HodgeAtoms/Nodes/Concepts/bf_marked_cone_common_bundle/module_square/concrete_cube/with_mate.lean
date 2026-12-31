module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.concrete_cube.continuation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.combined_mate.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.tests.setup
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
set_option quotPrecheck false
attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb
open CategoryTheory.Sheaf CategoryTheory.Limits
attribute [local instance] smallEtaleHasDerivedCategory MarkedConeSlice.hFl MarkedConeSlice.hAb _root_.Child1
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))
local notation "sl(" Z ")" => (StackOver.ofSlice (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z))
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "reindex(" R "," Z "," W "," a ")" => SheafOfModules.pushforward.{1} (F := R) (R := ringCatSheaf ringF(Z)) (S := ringCatSheaf ringF(W))
  ⟨Functor.whiskerRight (a).inv (forget₂ CommRingCat RingCat.{1})⟩

attribute [local irreducible] Sheaf.modulePullback
  Sheaf.moduleDirectImage Sheaf.modulePullbackDirectImageAdjunction Sheaf.ringedToposTotalLeftPullback
attribute [local implicit_reducible] StackOver.ofSlice StackOver.toOver
set_option cleanup.letToHave false
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
/-- The chart cube and its section-level comparison for every compatible mate. -/
@[blueprint "HodgeAtoms.Stack.markedChartCubeWithMate"]
theorem markedChartCubeWithMate {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))}
    (p : StackOver.Hom X B) (Z W : MarkedConeSlice X)
    (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (el : IsRepresentableWith (HoldsViaSome @Etale) l) (el' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom)
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h)

    [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence]
    (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ reindex(R,Z,W,a))
    (he : (∀ V z, φ.structureMap.hom.app V z =
          a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)))
    (hβ :
      let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
      (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
          adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
          HEq (U₀.map (adj.homEquiv M ((reindex(R,Z,W,a)).obj M)
            (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app ((reindex(R,Z,W,a)).obj M))
            (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M))))) :
    let c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left) := ⟨U,l,el,P,g,s,m,o,d⟩
    let c' : RelativeConeEmbeddingChart (X := (sl(W)).X) (S := B.X) (W.e.hom ≫ p.left) := ⟨U,l',el',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let q' : C(W) := ((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj E'
    let : (etaleTopology (sl(Z)).X.toSchPseudofunctor).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify (etaleTopology (sl(Z)).X.toSchPseudofunctor) AddCommGrpCat.{1} := inferInstance
    let : (etaleTopology (sl(Z)).X.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor))) := inferInstance
    let : ((etaleTopology (sl(Z)).X.toSchPseudofunctor).over E.object).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify ((etaleTopology (sl(Z)).X.toSchPseudofunctor).over E.object) AddCommGrpCat.{1} := inferInstance
    let : ((etaleTopology (sl(Z)).X.toSchPseudofunctor).over E.object).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (sl(Z)).X.toSchPseudofunctor).over E.object))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (sl(Z)).X.toSchPseudofunctor).over E.object))) := inferInstance
    let : J(Z).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify J(Z) AddCommGrpCat.{1} := inferInstance
    let : J(Z).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf ringF(Z))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ringF(Z))) := inferInstance
    let : (J(Z).over q).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify (J(Z).over q) AddCommGrpCat.{1} := inferInstance
    let : (J(Z).over q).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf (ringF(Z).over q))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (ringF(Z).over q))) := inferInstance
    let : (etaleTopology (sl(W)).X.toSchPseudofunctor).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify (etaleTopology (sl(W)).X.toSchPseudofunctor) AddCommGrpCat.{1} := inferInstance
    let : (etaleTopology (sl(W)).X.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sl(W)).X.toSchPseudofunctor))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (sl(W)).X.toSchPseudofunctor))) := inferInstance
    let : ((etaleTopology (sl(W)).X.toSchPseudofunctor).over E'.object).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify ((etaleTopology (sl(W)).X.toSchPseudofunctor).over E'.object) AddCommGrpCat.{1} := inferInstance
    let : ((etaleTopology (sl(W)).X.toSchPseudofunctor).over E'.object).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (sl(W)).X.toSchPseudofunctor).over E'.object))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing (sl(W)).X.toSchPseudofunctor).over E'.object))) := inferInstance
    let : J(W).HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify J(W) AddCommGrpCat.{1} := inferInstance
    let : J(W).WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf ringF(W))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf ringF(W))) := inferInstance
    let : (J(W).over q').HasSheafCompose (forget₂ CommRingCat RingCat.{1}) := inferInstance
    let : HasWeakSheafify (J(W).over q') AddCommGrpCat.{1} := inferInstance
    let : (J(W).over q').WEqualsLocallyBijective AddCommGrpCat.{1} := inferInstance
    let : Abelian (SheafOfModules.{1} (ringCatSheaf (ringF(W).over q'))) := inferInstance
    let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (ringF(W).over q'))) := inferInstance
    let y := etaleElemToCoGroth E'.object
      (Functor.elementsMk E'.object.V.obj (op E'.U)
        (E'.chart.inv.hom.app (op E'.U) (𝟙 E'.U)))
    let j₀ : R.obj q' ≅ q :=
      (b.app y).trans (markedChartPointIso p Z W U P l l' el el' g s m d d' α).val
    let R₁ := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
    let R₂ := structureSheafCommRing (sl(W)).X.toSchPseudofunctor
    let X₁ : AlgebraicSpaceEtaleObject (sl(Z)).X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,el⟩
    let X₂ : AlgebraicSpaceEtaleObject (sl(W)).X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',el'⟩
    let S₁ := R₁.over X₁
    let S₂ := R₂.over X₂
    let T₁ := ringF(Z).over q
    let T₂ := ringF(W).over q'
    let J₁ := (etaleTopology (sl(Z)).X.toSchPseudofunctor).over X₁
    let J₂ := (etaleTopology (sl(W)).X.toSchPseudofunctor).over X₂
    let K₁ := J(Z).over q
    let K₂ := J(W).over q'
    let D₂ := Over.post (X := q') R ⋙ Over.map j₀.hom
    let a₂ : D₂.op ⋙ T₁.obj ≅ T₂.obj := Functor.isoWhiskerLeft (Over.forget q').op a
    ∀ [D₂.IsContinuous K₂ K₁] [D₂.IsCocontinuous K₂ K₁]
      (g₁ : RingedToposMorphism T₁ T₂) (ε₁ : g₁.geometric.L ≅ D₂.sheafPushforwardContinuous (Type 1) K₂ K₁),
    let G₂ := SheafOfModules.pushforward.{1} (F := D₂) (R := ringCatSheaf T₁) (S := ringCatSheaf T₂)
      ⟨Functor.whiskerRight a₂.inv (forget₂ CommRingCat RingCat.{1})⟩
    let U₂ := SheafOfModules.toSheaf (ringCatSheaf T₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{1})
    ∀ Φ : modulePullback T₁ T₂ g₁ ≅ G₂,
      (∀ V z, g₁.structureMap.hom.app V z =
        a₂.hom.app V ((ε₁.hom.app ((sheafCompose K₁ (forget CommRingCat.{1})).obj T₁)).hom.app V z)) →
      (∀ (adj : modulePullback T₁ T₂ g₁ ⊣ moduleDirectImage g₁),
        adj = modulePullbackDirectImageAdjunction _ _ g₁ → ∀ M,
        HEq (U₂.map (adj.homEquiv M (G₂.obj M) (Φ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying g₁)).hom.app (G₂.obj M))
          (g₁.geometric.adj.homEquiv (U₂.obj M) _ (ε₁.hom.app (U₂.obj M)))) →
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hq' : (AsSmall.down.obj q').base.left = U :=
      (E'.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let A₁ := flatSlice_vectorModuleRealization Z.F Z.site q
    let A₂ := flatSlice_vectorModuleRealization W.F W.site q'
    let L := m.conormal
    let F₁ : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T₁) := hq ▸ A₁.choose_spec.choose
    let M₁ := F₁.obj L
    let F₂ : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf T₂) := hq' ▸ A₂.choose_spec.choose
    let M₂ := F₂.obj L
    ∀ (t : G₂.obj M₁ ≅ M₂),
        MarkedNativeFlatSectionTransport Z.F W.F Z.site W.site q q' hq hq' L D₂ a₂ t →
    ∀ (r₁ : RingedToposMorphism R₁ S₁) (l₁ : RingedToposMorphism ringF(Z) T₁)
      (er₁ : r₁.geometric.L ≅ (etaleTopology (sl(Z)).X.toSchPseudofunctor).overPullback (Type 1) X₁)
      (el₁ : l₁.geometric.L ≅ J(Z).overPullback (Type 1) q)
      (w₁ : RingedToposMorphism S₁ T₁)
      (c₁ : RingedToposMorphism.Iso (r₁.comp w₁) (topos(Z).comp l₁))
      (ρ₁ : Sheaf.modulePullback R₁ (R₁.over X₁) r₁ ≅
        SheafOfModules.overFunctor (ringCatSheaf R₁) X₁)
      (σ₁ : Sheaf.modulePullback ringF(Z) (ringF(Z).over q) l₁ ≅
        SheafOfModules.overFunctor (ringCatSheaf ringF(Z)) q),
      (isNormalizedSliceRestriction R₁ X₁ r₁ er₁ ρ₁ ∧
      isNormalizedSliceRestriction ringF(Z) q l₁ el₁ σ₁) →
    let J₀ := etaleTopology (sl(Z)).X.toSchPseudofunctor
    let qb := schemeChartToBigFlat Z.F ⋙ (AsSmall.up : _ ⥤ C(Z))
    let D₀ := inducedFunctor (fun a : SchemeChartEtaleObjectData (sl(Z)).X.toSchPseudofunctor => a.object)
    let d₁ := (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site Z.hM.1).choose
    (∃ B₀ : Over E.object,
    ∃ p₀ : (topos(Z).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj E.object))).obj.obj (op q),
      (geometricChartComparison (J := J₀) D₀ qb topos(Z).geometric d₁ E).hom.app (op q) p₀ =
        ((sheafificationAdjunction J(Z) (Type 1)).unit.app (yoneda.obj q)).app (op q) (𝟙 q) ∧
      ∀ V' : Over q, ∃
        (pt : (topos(Z).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj B₀.left))).obj.obj (op V'.left))
        (y : (w₁.geometric.L.obj ((presheafToSheaf (J₀.over E.object) (Type 1)).obj (yoneda.obj B₀))).obj.obj (op V')),
        (topos(Z).geometric.L.map ((presheafToSheaf J₀ (Type 1)).map (yoneda.map B₀.hom))).hom.app (op V'.left) pt =
          (topos(Z).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj E.object))).obj.map V'.hom.op p₀ ∧
        ChartPointsMatch E.object q R₁ ringF(Z) topos(Z) r₁ l₁ w₁ c₁ er₁ el₁ (B := B₀) (W := V') pt y) →
    ∀ (r₂ : RingedToposMorphism R₂ S₂) (l₂ : RingedToposMorphism ringF(W) T₂)
      (er₂ : r₂.geometric.L ≅ (etaleTopology (sl(W)).X.toSchPseudofunctor).overPullback (Type 1) X₂)
      (el₂ : l₂.geometric.L ≅ J(W).overPullback (Type 1) q')
      (w₂ : RingedToposMorphism S₂ T₂)
      (c₂ : RingedToposMorphism.Iso (r₂.comp w₂) (topos(W).comp l₂))
      (ρ₂ : Sheaf.modulePullback R₂ (R₂.over X₂) r₂ ≅
        SheafOfModules.overFunctor (ringCatSheaf R₂) X₂)
      (σ₂ : Sheaf.modulePullback ringF(W) (ringF(W).over q') l₂ ≅
        SheafOfModules.overFunctor (ringCatSheaf ringF(W)) q'),
      (isNormalizedSliceRestriction R₂ X₂ r₂ er₂ ρ₂ ∧
      isNormalizedSliceRestriction ringF(W) q' l₂ el₂ σ₂) →
    let J₀ := etaleTopology (sl(W)).X.toSchPseudofunctor
    let qb := schemeChartToBigFlat W.F ⋙ (AsSmall.up : _ ⥤ C(W))
    let D₀ := inducedFunctor (fun a : SchemeChartEtaleObjectData (sl(W)).X.toSchPseudofunctor => a.object)
    let d₁ := (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site W.hM.1).choose
    (∃ B₀ : Over E'.object,
    ∃ p₀ : (topos(W).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj E'.object))).obj.obj (op q'),
      (geometricChartComparison (J := J₀) D₀ qb topos(W).geometric d₁ E').hom.app (op q') p₀ =
        ((sheafificationAdjunction J(W) (Type 1)).unit.app (yoneda.obj q')).app (op q') (𝟙 q') ∧
      ∀ V' : Over q', ∃
        (pt : (topos(W).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj B₀.left))).obj.obj (op V'.left))
        (y : (w₂.geometric.L.obj ((presheafToSheaf (J₀.over E'.object) (Type 1)).obj (yoneda.obj B₀))).obj.obj (op V')),
        (topos(W).geometric.L.map ((presheafToSheaf J₀ (Type 1)).map (yoneda.map B₀.hom))).hom.app (op V'.left) pt =
          (topos(W).geometric.L.obj ((presheafToSheaf J₀ (Type 1)).obj (yoneda.obj E'.object))).obj.map V'.hom.op p₀ ∧
        ChartPointsMatch E'.object q' R₂ ringF(W) topos(W) r₂ l₂ w₂ c₂ er₂ el₂ (B := B₀) (W := V') pt y) →
    let r := W.e.trans Z.e.symm
    let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
    let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
    let F := etalePostcompFunctor (X := (sl(Z)).X) (Y := (sl(W)).X) r.hom hg
    let f := inducedEtaleRingedToposMorphism r.hom Z.hM.1 W.hM.1
    let η := (α_ l' W.e.hom Z.e.inv).symm ≪≫ Bicategory.whiskerRightIso α.symm Z.e.inv ≪≫
      (α_ l Z.e.hom Z.e.inv) ≪≫ Bicategory.whiskerLeftIso l Z.e.unit.symm ≪≫ (ρ_ l)
    let B₁ := (moduleDirectImage w₁).obj M₁
    let fixes₁ := isChartFlatModuleModel Z.F Z.hF Z.hStk Z.site Z.hM.1 c L topos(Z)
      (bigFlatToSmallEtaleRingedTopos_spec Z.F Z.hF Z.hStk Z.site Z.hM.1).choose r₁ l₁ w₁ c₁ er₁ el₁ hq M₁ rfl
    let B₂ := (moduleDirectImage w₂).obj M₂
    let fixes₂ := isChartFlatModuleModel W.F W.hF W.hStk W.site W.hM.1 c' L topos(W)
      (bigFlatToSmallEtaleRingedTopos_spec W.F W.hF W.hStk W.site W.hM.1).choose r₂ l₂ w₂ c₂ er₂ el₂ hq' M₂ rfl
    ∀ Q : Prop, (
    let J := etaleTopology (sl(Z)).X.toSchPseudofunctor
    let I := etaleTopology (sl(W)).X.toSchPseudofunctor
    ∀ [F.IsContinuous I J] (aEt : F.op ⋙ R₁.obj ≅ R₂.obj) (jEt : F.obj X₂ ≅ X₁),
    let DE := Over.post (X := X₂) F ⋙ Over.map jEt.hom
    ∀ [DE.IsContinuous J₂ J₁] [DE.IsCocontinuous J₂ J₁],
    let aE : DE.op ⋙ (R₁.over X₁).obj ≅ (R₂.over X₂).obj :=
      Functor.isoWhiskerLeft (Over.forget X₂).op aEt
    let G₀ := SheafOfModules.pushforward.{1} (F := F) (R := ringCatSheaf R₁) (S := ringCatSheaf R₂)
      ⟨Functor.whiskerRight aEt.inv (forget₂ CommRingCat RingCat.{1})⟩
    let P₀ := SheafOfModules.pushforward.{1} (F := DE) (R := ringCatSheaf (R₁.over X₁))
      (S := ringCatSheaf (R₂.over X₂)) ⟨Functor.whiskerRight aE.inv (forget₂ CommRingCat RingCat.{1})⟩
    let res₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R₁) X₁
    let res₂ := SheafOfModules.overFunctor.{1} (ringCatSheaf R₂) X₂
    ∀ [G₀.IsEquivalence] [P₀.IsEquivalence] (jE : G₀ ⋙ res₂ ≅ res₁ ⋙ P₀),
      (∀ M (X₁ : Over X₂) m, (jE.hom.app M).val.app (op X₁) m = m) →
      HEq jEt.hom.φ (𝟙 (AlgSpace.ofScheme.obj U)) →
      (∀ (T : Scheme.{0}ᵒᵖ) x (y : T.unop ⟶ U), HEq x y →
        HEq (jEt.hom.α T x).hom ((Pseudofunctor.StrongTrans.isoApp η ⟨T⟩).hom.toNatTrans.app
          (ULift.up (Discrete.mk y)))) →
    let U₀ := SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
    ∀ (ε : f.geometric.L ≅ F.sheafPushforwardContinuous (Type 1) I J)
      (γ : Sheaf.modulePullback.{1} R₁ R₂ f ≅ G₀)
      (p₀ : ∀ A, ((sectionPairFunctor r.hom Z.hM.1 W.hM.1).obj (F.obj A)).obj.obj (op A)),
      (∀ A, etalePostcompSectionPairToHom Z.hM.1 W.hM.1 r.hom hg (p₀ A) = 𝟙 (F.obj A)) →
      (∀ (M : Sheaf J (Type 1)) (A : AlgebraicSpaceEtaleObject (sl(W)).X.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((f.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
      (∀ (adj : Sheaf.modulePullback R₁ R₂ f ⊣ Sheaf.moduleDirectImage f),
        adj = Sheaf.modulePullbackDirectImageAdjunction R₁ R₂ f → ∀ M,
        HEq (U₀.map (adj.homEquiv M (G₀.obj M) (γ.hom.app M)) ≫
          (eqToIso (Sheaf.moduleDirectImage_comp_underlying f)).hom.app (G₀.obj M))
          (f.geometric.adj.homEquiv (U₀.obj M) _ (ε.hom.app (U₀.obj M)))) →
    (∀ V₀ z, f.structureMap.hom.app V₀ z =
      aEt.hom.app V₀ ((ε.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj R₁)).hom.app V₀ z)) →
    ∀ (h : RingedToposMorphism S₁ S₂) (ε₂ : h.geometric.L ≅ DE.sheafPushforwardContinuous (Type 1) J₂ J₁),
    let G₁ := SheafOfModules.pushforward.{1} (F := DE) (R := ringCatSheaf S₁) (S := ringCatSheaf S₂)
      ⟨Functor.whiskerRight aE.inv (forget₂ CommRingCat RingCat.{1})⟩
    let U₁ := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose J₁ (forget AddCommGrpCat.{1})
    ∀ Ψ : modulePullback S₁ S₂ h ≅ G₁,
      (∀ V z, h.structureMap.hom.app V z =
        aE.hom.app V ((ε₂.hom.app ((sheafCompose J₁ (forget CommRingCat.{1})).obj S₁)).hom.app V z)) →
      (∀ (adj : modulePullback S₁ S₂ h ⊣ moduleDirectImage h),
        adj = modulePullbackDirectImageAdjunction _ _ h → ∀ M,
        HEq (U₁.map (adj.homEquiv M (G₁.obj M) (Ψ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying h)).hom.app (G₁.obj M))
          (h.geometric.adj.homEquiv (U₁.obj M) _ (ε₂.hom.app (U₁.obj M)))) →
    ∀ (iE : RingedToposMorphism.Iso (f.comp r₂) (r₁.comp h)),
    (∀ X, ((modulePullbackCompIso r₁ h).inv ≫ (modulePullbackTwoIso iE).inv ≫
      (modulePullbackCompIso f r₂).hom).app X ≫ ρ₂.hom.app ((modulePullback.{1} R₁ R₂ f).obj X) ≫ res₂.map (γ.hom.app X) =
      Ψ.hom.app ((modulePullback.{1} R₁ (R₁.over X₁) r₁).obj X) ≫ P₀.map (ρ₁.hom.app X) ≫ jE.inv.app X) →
    ∀ [G₂.IsEquivalence]
      (iF : RingedToposMorphism.Iso (φ.comp l₂) (l₁.comp g₁))
      (j₁ : (reindex(R,Z,W,a)) ⋙ SheafOfModules.overFunctor (ringCatSheaf ringF(W)) q' ≅ SheafOfModules.overFunctor (ringCatSheaf ringF(Z)) q ⋙ G₂)
      (_hj : ∀ M₁ (W₀ : Over q') m, (j₁.hom.app M₁).val.app (op W₀) m = m)
    (_hj₀ : ∀ Z₁, ((modulePullbackCompIso l₁ g₁).inv ≫ (modulePullbackTwoIso iF).inv ≫
      (modulePullbackCompIso φ l₂).hom).app Z₁ ≫ σ₂.hom.app (((modulePullback _ _ φ)).obj Z₁) ≫
      ((SheafOfModules.overFunctor.{1} (ringCatSheaf ringF(W)) q')).map (β.hom.app Z₁) =
      Φ.hom.app (((modulePullback _ _ l₁)).obj Z₁) ≫ G₂.map (σ₁.hom.app Z₁) ≫ j₁.inv.app Z₁),
    ∀ esq : RingedToposMorphism.Iso (w₁.comp g₁) (h.comp w₂),
    (∀ X : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R₁)),
    (ringedToposTotalLeftPullback _ _ g₁).map
      ((ringedToposDerivedPullbackSquareIso r₁ l₁ (topos(Z)) w₁ c₁).inv.app X) ≫
    (ringedToposDerivedPullbackSquareIso φ g₁ l₁ l₂ iF).hom.app
      ((ringedToposTotalLeftPullback _ _ (topos(Z))).obj X) ≫
    (ringedToposTotalLeftPullback _ _ l₂).map
      ((ringedToposDerivedPullbackSquareIso f φ (topos(Z)) (topos(W)) sq).hom.app X) =
    (ringedToposDerivedPullbackSquareIso w₁ w₂ h g₁ esq).inv.app
      ((ringedToposTotalLeftPullback _ _ r₁).obj X) ≫
    (ringedToposTotalLeftPullback _ _ w₂).map
      ((ringedToposDerivedPullbackSquareIso f h r₁ r₂ iE).hom.app X) ≫
    (ringedToposDerivedPullbackSquareIso r₂ l₂ (topos(W)) w₂ c₂).inv.app
      ((ringedToposTotalLeftPullback _ _ f).obj X)) →
    (∀ (j : (modulePullback S₁ S₂ h).obj B₁ ≅ B₂),
      MarkedChartMateEquation w₁ w₂ h g₁ esq M₁ M₂ (Φ.app M₁ ≪≫ t) j →
      MarkedChartConormalComparison m Z.hM.1 W.hM.1 l l' el el' DE aE B₁ B₂
        (markedChartComparisonMap Ψ j) fixes₁ fixes₂) → Q) → Q := by
  refine @fun coFl cocFl g₁ ε₁ Φ hg₁ hΦ t ht
    r₁ l₁ er₁ el₁ w₁ c₁ ρ₁ σ₁ hn₁ pt₁
    r₂ l₂ er₂ el₂ w₂ c₂ ρ₂ σ₂ hn₂ pt₂ Q nextStep => ?_
  refine markedChartCubeContinuation p Z W U P l l' el el' g s m d d' α R post dense b a hb
    φ e β he hβ g₁ ε₁ Φ hg₁ hΦ r₁ l₁ er₁ el₁ w₁ c₁ ρ₁ σ₁ hn₁ pt₁ r₂ l₂ er₂ el₂ w₂ c₂ ρ₂ σ₂ hn₂ pt₂ Q ?_
  refine @fun cont aEt jEt contE cocE eqG eqP jE hjE hjEt hjcell
    ε γ p₀ h₀ hε hγ haEt h ε₂ Ψ hh hΨ iE hEt eqFl iF jF hjF hFl esq hcube => ?_
  exact @nextStep cont aEt jEt contE cocE eqG eqP jE hjE hjEt hjcell ε γ p₀ h₀ hε hγ haEt h ε₂ Ψ hh hΨ iE hEt eqFl iF jF hjF hFl esq hcube
    (markedChartCombinedMate p Z W U P l l' el el' g s m d d'
    r₁ l₁ er₁ el₁ w₁ c₁ r₂ l₂ er₂ el₂ w₂ c₂ _
    _ h ε₂ Ψ hh hΨ _ _ g₁ ε₁ Φ hg₁ hΦ t
    (Classical.choice (markedChartTestSetup p Z W U P l l' el el' g s m d d' α R b a hb)) ht esq)

end HodgeAtoms.Stack
