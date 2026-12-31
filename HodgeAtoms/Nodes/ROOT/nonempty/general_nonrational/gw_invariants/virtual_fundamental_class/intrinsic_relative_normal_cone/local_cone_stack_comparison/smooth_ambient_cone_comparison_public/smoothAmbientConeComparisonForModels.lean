module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_comparison_public.SmoothAmbientConeComparisonWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.stage_finish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_exists

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))

set_option cleanup.letToHave false in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The smooth-ambient cone comparison for *given* cotangent models `Ω`, `Ω'`
and conormal differentials `d`, `d'` satisfying the smooth-chart laws: there is
a comparison witness whose presentation is built from the supplied form
identifications as in `smoothAmbientConeQuotientEquivalence`, together with
the additivity of the four form identifications and the duality laws for `d'`
and for the pullback of `d` along `h`. -/
@[blueprint "smooth_ambient_cone_comparison_for_models"]
theorem smoothAmbientConeComparisonForModels
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (hSm : IsSmoothOver S)
    (hAtl : ∃ a : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((a.map.app (.mk (Opposite.op a.U))).toFunctor.obj
        (show ULift.{1} (Discrete (a.U ⟶ a.U)) from ⟨⟨𝟙 a.U⟩⟩))))
    (P P' U U' : Over B)
    [LocallyOfFiniteType P.hom] [LocallyOfFiniteType P'.hom]
    [LocallyOfFiniteType U.hom] [LocallyOfFiniteType U'.hom]
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (pBase : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom))
    (p'Base : Pseudofunctor.StrongTrans.Modification (p'.vcomp S.toBase) (schemeStackMap P'.hom))
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Etale h.left] [Smooth q.left]
    (overS :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q.left).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let RP := ringCatSheaf (SmallRing P.left)
    let RP' := ringCatSheaf (SmallRing P'.left)
    letI := derivedSheafLocallySmall.{1} RP
    letI := derivedSheafLocallySmall.{1} RP'
    letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
    letI locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := S.X) (f := p') hP' hS a
    let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
      p hP hS A locP
    let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) S.X
      p' hP' hS A' locP'
    ∀ (Ω : P.left.Modules) (Ω' : P'.left.Modules)
      (hΩ : Scheme.Modules.isFiniteLocallyFree P.left Ω)
      (hΩ' : Scheme.Modules.isFiniteLocallyFree P'.left Ω')
      (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P.left ((DerivedCategory.homologyFunctor _ 0).obj L))
      (model' : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P'.left ((DerivedCategory.homologyFunctor _ 0).obj L'))
      (d : (Scheme.Hom.conormal i.left).obj ⟶ (Scheme.Modules.pullback i.left).obj Ω)
      (d' : (Scheme.Hom.conormal i'.left).obj ⟶ (Scheme.Modules.pullback i'.left).obj Ω')
      (hd : @IsSmoothChartConormalDifferential S.X hS P.left U.left p hP a locP i.left _ Ω model d)
      (hd' : @IsSmoothChartConormalDifferential S.X hS P'.left U'.left p' hP' a locP' i'.left _ Ω' model' d'),
    ∃ (source target : LocallyDiscrete (Over U'.left)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (quotientMap : source ⟶ target)
      (presentation : SmoothAmbientConeQuotientPresentation U'.left source target)
      (sourceA sourceB targetA targetB : Sheaf (Scheme.fppfTopology.over U'.left) AddCommGrpCat.{0})
      (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅
        LinearForms ((Scheme.Modules.pullback i'.left).obj Ω') (UnitModule U'.left))
      (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅
        LinearForms (Scheme.Hom.conormal i'.left).obj (UnitModule U'.left))
      (eA : targetA.obj ⋙ forget AddCommGrpCat ≅
        LinearForms ((Scheme.Modules.pullback h.left).obj
          ((Scheme.Modules.pullback i.left).obj Ω)) (UnitModule U'.left))
      (eB : targetB.obj ⋙ forget AddCommGrpCat ≅
        LinearForms ((Scheme.Modules.pullback h.left).obj
          (Scheme.Hom.conormal i.left).obj) (UnitModule U'.left))
      (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB)
      (addA' : LinearFormsModelAdditive eA') (addB' : LinearFormsModelAdditive eB')
      (addA : LinearFormsModelAdditive eA) (addB : LinearFormsModelAdditive eB)
      (dualδ' : IsDualLinearFormsMap d' eA' eB' δ')
      (dualδ : IsDualLinearFormsMap ((Scheme.Modules.pullback h.left).map d) eA eB δ),
      SmoothAmbientConeComparisonWitness S hS P P' U U' p p' hp hp' i i' h q overS sq a
        source target quotientMap presentation ∧
      presentation.V' = (Scheme.Modules.pullback i'.left).obj Ω' ∧
      presentation.I' = (Scheme.Hom.conormal i'.left).obj ∧
      presentation.V = (Scheme.Modules.pullback h.left).obj
        ((Scheme.Modules.pullback i.left).obj Ω) ∧
      presentation.I = (Scheme.Modules.pullback h.left).obj
        (Scheme.Hom.conormal i.left).obj ∧
      presentation.A' = sourceA ∧ presentation.B' = sourceB ∧
      presentation.A = targetA ∧ presentation.B = targetB ∧
      HEq presentation.formsA' eA' ∧ HEq presentation.formsB' eB' ∧
      HEq presentation.formsA eA ∧ HEq presentation.formsB eB ∧
      HEq presentation.δ' δ' ∧ HEq presentation.δ δ ∧
      presentation.sourceCone = yoneda.obj (Over.mk i'.left.normalConeToBase) ∧
      presentation.targetCone =
        yoneda.obj ((Over.pullback h.left).obj (Over.mk i.left.normalConeToBase)) ∧
      HEq presentation.sourceConeMap
        (fun T c => eB'.inv.app (op T) ((normalConeCanonicalDegreeOne i'.left).app (op T) c)) ∧
      HEq presentation.targetConeMap
        (fun T b => eB.inv.app (op T)
          ((Scheme.Modules.pullbackComp T.hom h.left).hom.app
              (Scheme.Hom.conormal i.left).obj ≫
            (normalConeCanonicalDegreeOne i.left).app (op ((Over.map h.left).obj T))
              (((Over.mapPullbackAdj h.left).homEquiv T
                (Over.mk i.left.normalConeToBase)).symm b) ≫
            (Scheme.Modules.pullbackComp T.hom h.left).inv.app (UnitModule U.left) ≫
            (Scheme.Modules.pullback T.hom).map
              (Scheme.Modules.pullbackObjUnitIso h.left).hom)) := by
  refine fun Ω Ω' hΩ hΩ' model model' d d' hd hd' => ?_
  classical
  have hq : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap q.left) :=
    schemeStackMap_isRepresentableWith_smooth q.left
  have hqTrue : IsRepresentableWith (fun _ _ _ => True) (schemeStackMap q.left) := by
    refine ⟨hq.1, hq.2.1, fun T t => ?_⟩
    obtain ⟨R, _⟩ := hq.2.2 T t
    exact ⟨R, trivial⟩
  have hpTrue : IsRepresentableWith (fun _ _ _ => True) p := by
    refine ⟨hp.1, hp.2.1, fun T t => ?_⟩
    obtain ⟨R, _⟩ := hp.2.2 T t
    exact ⟨R, trivial⟩
  have hp'True : IsRepresentableWith (fun _ _ _ => True) p' := by
    refine ⟨hp'.1, hp'.2.1, fun T t => ?_⟩
    obtain ⟨R, _⟩ := hp'.2.2 T t
    exact ⟨R, trivial⟩
  have := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing P.left))
  have := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing P'.left))
  obtain ⟨Ωq, hΩq, ⟨modelq⟩⟩ := @smoothSchemeCotangentDegreeZero (schemeStack P.left)
    (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)) P'.left
    (schemeStackMap q.left)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left))
    hq hqTrue
    (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)).nonempty_smoothAtlas.some
    (DerivedInstance (ringCatSheaf (SmallRing P'.left)))
  have hV : Scheme.Modules.isFiniteLocallyFree U.left
      ((Scheme.Modules.pullback i.left).obj Ω) := by
    have hflf := ((FiniteLocallyFreeSheaf.pullback i.left).obj ⟨Ω, hΩ⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at hflf
  have hV' : Scheme.Modules.isFiniteLocallyFree U'.left
      ((Scheme.Modules.pullback i'.left).obj Ω') := by
    have hflf := ((FiniteLocallyFreeSheaf.pullback i'.left).obj ⟨Ω', hΩ'⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at hflf
  have hVq : Scheme.Modules.isFiniteLocallyFree U'.left
      ((Scheme.Modules.pullback i'.left).obj Ωq) := by
    have hflf := ((FiniteLocallyFreeSheaf.pullback i'.left).obj ⟨Ωq, hΩq⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at hflf
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (SmallRing P.left))) :=
    DerivedInstance (ringCatSheaf (SmallRing P.left))
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (SmallRing P'.left))) :=
    DerivedInstance (ringCatSheaf (SmallRing P'.left))
  obtain ⟨j, act, hjapp, -, -, hact⟩ :=
    normalConeTangentActionExists hS p
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left))
      hp hpTrue a i.left Ω hV d
      (fun R V eV v hv Q _ chart hc r s er es => by
        obtain ⟨e, aV, hlaw⟩ := hd.chart_compatible R V eV v hv Q chart hc r s er es
        exact ⟨hlaw.flat, e, hlaw.conormal_comp⟩)
  have hdeg : j = normalConeCanonicalDegreeOne i.left := by
    ext T c
    obtain ⟨T⟩ := T
    exact (hjapp T c).trans (normalConeCanonicalDegreeOne_app i.left T c).symm
  subst hdeg
  obtain ⟨j', act', hj'app, -, -, hact'⟩ :=
    normalConeTangentActionExists hS p'
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left))
      hp' hp'True a i'.left Ω' hV' d'
      (fun R V eV v hv Q _ chart hc r s er es => by
        obtain ⟨e, aV, hlaw⟩ := hd'.chart_compatible R V eV v hv Q chart hc r s er es
        exact ⟨hlaw.flat, e, hlaw.conormal_comp⟩)
  have hdeg' : j' = normalConeCanonicalDegreeOne i'.left := by
    ext T c
    obtain ⟨T⟩ := T
    exact (hj'app T c).trans (normalConeCanonicalDegreeOne_app i'.left T c).symm
  subst hdeg'
  refine SmoothAmbientConeGeometry.stageFinish S hS hSm hAtl P P' U U' p p' hp hp'
    pBase p'Base i i' h q overS sq a
    (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)).nonempty_smoothAtlas.some
    hq Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq d d'
    (normalConeCanonicalDegreeOne i.left) (normalConeCanonicalDegreeOne i'.left)
    ⟨hd, hd'⟩ hV hV' hVq act act' hact hact' ?_
  refine fun actD α κ u zeroE zeroD zeroC' scaleC' scaleD actionLaws
    sourceA sourceB targetA targetB AK eA' eB' eA eB eK additiveLaws
    δ' δ φ₀ φ₁ ν comm zero dualLaws => ?_
  obtain ⟨s, t, m, pres, hrest⟩ :=
    smoothAmbientConeQuotientEquivalence S hS hSm hAtl P P' U U' p p' hp hp'
      pBase p'Base i i' h q overS sq a
      (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P.left)).nonempty_smoothAtlas.some
      hq Ω Ω' Ωq hΩ hΩ' hΩq model model' modelq d d'
      (normalConeCanonicalDegreeOne i.left) (normalConeCanonicalDegreeOne i'.left)
      ⟨hd, hd'⟩ hV hV' hVq act act' actD α κ u zeroE zeroD zeroC' scaleC' scaleD
      actionLaws sourceA sourceB targetA targetB AK eA' eB' eA eB eK additiveLaws
      δ' δ φ₀ φ₁ ν comm zero dualLaws
  exact ⟨s, t, m, pres, sourceA, sourceB, targetA, targetB, eA', eB', eA, eB, δ', δ, additiveLaws.1, additiveLaws.2.1, additiveLaws.2.2.1, additiveLaws.2.2.2.1, dualLaws.2.2.2.2.1, dualLaws.2.2.2.2.2, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end HodgeAtoms.Stack
