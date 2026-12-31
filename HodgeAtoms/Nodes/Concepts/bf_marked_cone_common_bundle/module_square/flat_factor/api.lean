module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.to_etale.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_projection.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_factor.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_projection.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
open CategoryTheory.Limits MonoidalCategory
universe w
set_option backward.isDefEq.respectTransparency false in
/-- Factorization for the projection precomposed with cotangent descent. -/
def MarkedSectionAfterDescent
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (d : L' ⟶ L)
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V)))
    (D₁ : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))) :
    letI := derived_monoidal_structure T
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    let c' := (derivedSheafMonoidalClosed T).some
    let j := monoidalClosedIhomFlipUnitIsoChange c c'
    ∀ hD : D₁ = F.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    let Q := D₁.obj (op L')
    ∀ (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)),
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    (restrictEt.obj L ⟶ (DerivedCategory.singleFunctor EtU (-1)).obj
        ((Sheaf.moduleDirectImage vSlice).obj M)) → Prop := by
  intro F c c' j hD Q z FlU EtU restrictEt x
  exact MarkedSectionFactor U V R T v rEt rFl vSlice square restrictionEt restrictionFl
    L' M D₁ hD z (restrictEt.map d ≫ x)

set_option synthInstance.maxSize 512
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option backward.isDefEq.respectTransparency true in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- A signed flat comparison induces a section through an intrinsically normalized projection. -/
theorem markedFlatSectionFactor {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let SChart := inducedFunctor (fun b : SchemeChartEtaleObjectData X => b.object)
    let REAL := flatSlice_vectorModuleRealization F site q
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj SChart.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) q)
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U)
      (hM : ((@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj).IsQuasicoherent)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let M : QuasicoherentSheaf chart.U := ⟨_, hM⟩
    let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (dQC : M ⟶ G),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ REAL.choose_spec.choose
    let dEt := (Sheaf.moduleDirectImage.{1} vU).map (toFlat.map dQC)
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [loc : HasDerivedCategory.{1} E],
    let normalized := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart P U locX locP Ω omegaModel
      v d rEt rFl vU square eEt eFl sameScheme hM hG dQC loc
  let mFlat := toFlat.obj M
  let direct := Sheaf.moduleDirectImage.{1} vU
  let fixesM := isChartFlatModuleModel F hF hStk site hX chart M v d rEt rFl vU square eEt eFl
    sameScheme mFlat rfl
  -- The library conormal sheaf is compared with the pullback of the ideal sheaf.
  let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
    let := chart.isClosedImmersion
    chart.i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))

  let L := A.cotangentObject hX hS
  ∀ [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    [locFlU : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (O.over q)))]
    (restrictionEt : Sheaf.modulePullback R (R.over Z.object) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) Z.object)
    (restrictionFl : Sheaf.modulePullback O (O.over q) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf O) q)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).Additive]
    [(Sheaf.modulePullback (R.over Z.object) (O.over q) vU).Additive]
    (L' : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))) (δ : L' ⟶ L)
    (D₁ : (DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))),
    letI := derived_monoidal_structure O
    let W := Sheaf.ringedToposTotalLeftPullback R O v
    let c := derivedSheafMonoidalClosedData O
    ∀ hD : D₁ = W.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    ∀ z, NormalChartTransitivityData.existsMatchingMap
      (markedSignedSectionMap Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
        L (toFlat.map dQC) (D₁.map δ.op) z) normalized →
    ∃ x, @MarkedEtaleProjection _ S p hX hS A chart locX locP loc (direct.obj mFlat)
      (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom)) x ∧
      MarkedSectionAfterDescent Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
        L' δ mFlat D₁ hD z x := by
  intro X J R O K Z qb q SChart REAL v d rEt rFl vU square eEt eFl sameScheme hM hG M G
    dQC toFlat dEt E loc normalized mFlat direct fixesM conormalIso conormalLift L
    locFl locFlU restrictionEt restrictionFl limEt colEt addEt limFl colFl addFl addU
    L' δ D₁ W c hD z hm
  have hn := @markedFlatProjection Base F hF hStk site hX S p hS A chart P U locX locP Ω
    omegaModel v d rEt rFl vU square eEt eFl sameScheme hM hG dQC loc
  let good := @MarkedEtaleProjection _ S p hX hS A chart locX locP loc (direct.obj mFlat)
    (fun modelM => ∃ model, fixesM model ∧ HEq modelM.hom (conormalLift ≫ model.hom))
  have useMatch := markedSectionFactorOfMatch Z.object q R O v rEt rFl vU square restrictionEt
    restrictionFl L (toFlat.map dQC) δ D₁ hD z normalized good
  unfold MarkedProjectionMatch at hn
  unfold MarkedSectionAfterDescent
  with_reducible_and_instances
    exact useMatch hn hm

end HodgeAtoms.Stack
