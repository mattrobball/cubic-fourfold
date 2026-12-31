module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.concrete_cube.setup
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.point_arrow.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_points.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_over.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.global_etale.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_ring.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.structure_iso.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.module_transport.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.over_reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ring_equivalence
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_reindex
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

attribute [local irreducible] sliceExtensionTotalComparison sliceExtension Sheaf.modulePullback
  Sheaf.moduleDirectImage Sheaf.modulePullbackDirectImageAdjunction Sheaf.ringedToposTotalLeftPullback
attribute [local implicit_reducible] StackOver.ofSlice StackOver.toOver
/-- The normalized reindexings on both sites can be chosen simultaneously with
the chart points so that the derived comparison cube commutes. -/
theorem markedChartCubeContinuation {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))}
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
    let X₁ := E.object
    let X₂ := E'.object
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
    ∀ [D₂.IsContinuous K₂ K₁]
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
      ((ringedToposTotalLeftPullback _ _ f).obj X)) → Q) → Q := by
  -- Keep the two sets of chart restrictions as local abbreviations throughout.
  intro chart chart' _ _ E E' q q'
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    y j₀ R₁ R₂ X₁ X₂ S₁ S₂ T₁ T₂ J₁ J₂ K₁ K₂ D₂ a₂
    coFl g₁ ε₁ G₂ U₂ Φ hg₁ hΦ
    r₁ l₁ er₁ el₁ w₁ c₁ ρ₁ σ₁ hn₁ _ _ _ _ pt₁
    r₂ l₂ er₂ el₂ w₂ c₂ ρ₂ σ₂ hn₂ _ _ _ _ pt₂
    r hg sq F f η Q nextStep
  ·
    have jpt := markedChartPointArrow p Z W U P l l' el el' g s m d d' α hg
    have aux := jpt
    refine Exists.elim aux fun (jEt : F.obj X₂ ≅ X₁) aux => ?_
    have hjEt := aux.1
    have aux := aux.2
    have hjcell := aux.1
    have harrow := aux.2
    refine (markedConcreteChartSetup Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).elim fun p₀ hp₀ => ?_
    have h₀ := hp₀.1
    have aux := markedEtaleOverEquivalence Z.hM.1 W.hM.1 r hg
    have cont := aux.1
    have aux := aux.2
    have coc := aux.1
    have aux := aux.2
    have denseEt := aux.1
    have postEt := aux.2
    have aux := markedGlobalEtale Z.hM.1 W.hM.1 r hg p₀ h₀
    refine Exists.elim aux fun ε hε => ?_
    have aux := markedEtaleRingSections Z.hM.1 W.hM.1 r hg p₀ h₀ ε hε
    refine Exists.elim aux fun aEt haEt => ?_
    have hS := markedNormalizedStructureIso f F ε aEt haEt
    have aux := IntegralSubstack.markedReindexModuleIso f F ε aEt haEt
    refine Exists.elim aux fun γ hγ => ?_
    have hpost := (postEt E'.object).1
    have hden := (postEt E'.object).2
    have aux := markedOverEquivalence (J := etaleTopology (sl(Z)).X.toSchPseudofunctor) (K := etaleTopology (sl(W)).X.toSchPseudofunctor) F jEt
    have eqEt := aux.1
    have deEt := aux.2.1
    have coEt := aux.2.2
    let DE := Over.post (X := E'.object) F ⋙ Over.map jEt.hom
    let aE : DE.op ⋙ (R₁.over E.object).obj ≅ (R₂.over E'.object).obj := Functor.isoWhiskerLeft (Over.forget E'.object).op aEt
    have eqP := markedRingEquivalence DE (ringCatSheaf (R₁.over E.object)) (ringCatSheaf (R₂.over E'.object))
      (Functor.isoWhiskerRight aE.symm (forget₂ CommRingCat RingCat.{1}))
    have aux := markedRingedReindex (R₁.over E.object) (R₂.over E'.object) DE aE eqP
    refine Exists.elim aux fun h aux => ?_
    refine Exists.elim aux fun ε₂ aux => ?_
    refine Exists.elim aux fun Ψ aux => ?_
    have hiso := aux.1
    have aux := aux.2
    have hh := aux.1
    have aux := aux.2
    have hΨ := aux.1
    have _ := aux.2
    have hpost' := post q'
    have hden' := dense q'
    with_reducible_and_instances
      have aux := markedOverReindexSquare F jEt aEt f r₁ r₂ h ε er₁ er₂ ε₂ ρ₁ ρ₂ hn₁.1 hn₂.1 γ Ψ hγ (by with_reducible_and_instances exact hΨ) haEt hh
      refine Exists.elim aux.2 fun jE hi => ?_
      have hjE := hi.1
      refine Exists.elim hi.2 fun iE hiEt => ?_
      have aux := markedOverReindexSquare R j₀ a φ l₁ l₂ g₁ e el₁ el₂ ε₁ σ₁ σ₂ hn₁.2 hn₂.2 β Φ hβ (by with_reducible_and_instances exact hΦ) he hg₁
      have eqFl := aux.1
      refine Exists.elim aux.2 fun jF hi => ?_
      have hjF := hi.1
      refine Exists.elim hi.2 fun iF hiFl => ?_
      refine Exists.elim pt₁ fun B₁ hpt => Exists.elim hpt fun P₁₀ hpt₁ => ?_
    refine Exists.elim pt₂ fun B₂ hpt => Exists.elim hpt fun P₂₀ hpt₂ => ?_
    let τ₀ := markedChartPointIso p Z W U P l l' el el' g s m d d' α
    have cube := @hp₀.2 cont ε hε E E' jEt τ₀.val (by
        intro D₁ cB hc hd
        have h₁ := harrow D₁ cB hc hd
        refine Exists.elim h₁ fun t₀ h₀ => ⟨t₀,h₀.1,?_⟩
        exact h₀.2)
        inferInstance inferInstance inferInstance inferInstance r₁ r₂ l₁ l₂ er₁ er₂ el₁ el₂ ρ₁ hn₁.1 w₁ w₂ h g₁ c₁ c₂ iE iF B₁ P₁₀ hpt₁.1 hpt₁.2 B₂ P₂₀ hpt₂.1 hpt₂.2 inferInstance coFl ε₂ ε₁ hiEt.1 hiFl.1
    refine Exists.elim cube fun esq hcube => ?_
    have eqF : F.IsEquivalence := markedEtaleEquivalence (X := (sl(Z)).X) (Y := (sl(W)).X) r hg
    have eqG := markedRingEquivalence F (ringCatSheaf R₁) (ringCatSheaf R₂)
      (Functor.isoWhiskerRight aEt.symm (forget₂ CommRingCat RingCat.{1}))
    have n₁ := @nextStep cont aEt jEt inferInstance inferInstance eqG eqP jE hjE hjEt hjcell
    have n₂ := n₁ ε γ p₀ h₀ hε hγ haEt
    have n₃ := n₂ h ε₂ Ψ hh hΨ iE hiEt.2
    have n₄ := n₃ iF jF hjF hiFl.2
    with_reducible_and_instances exact n₄ esq hcube

end HodgeAtoms.Stack
