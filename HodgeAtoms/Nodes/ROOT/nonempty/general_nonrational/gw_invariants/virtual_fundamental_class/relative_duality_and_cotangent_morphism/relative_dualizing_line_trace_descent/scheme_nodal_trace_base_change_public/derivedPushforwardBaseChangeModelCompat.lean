module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.pullbackModelComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPushforwardModelIso
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.PerfectPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeDerivedPullbackIsoRingedSpace_fac.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import StacksFrontier.Homology.DerivedCategory.ModelComparisonBaseChange
import StacksFrontier.CategoryTheory.Adjunction.BaseChangeComparisonFactorization
import StacksFrontier.CategoryTheory.Localization.MapHomotopyCategoryAdjunctionCounit
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

namespace HodgeAtoms

local instance derivedPushforwardBaseChangeCompat_pullbackHasLeftDerived
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in
local notation "L[" f "]" => @Functor.totalLeftDerived _ _ _ _ _ _
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  (DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp (C := _))
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in
local notation "α[" f "]" => @Functor.totalLeftDerivedCounit _ _ _ _ _ _
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  (DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp (C := _))
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in
local notation "Rstd[" f "]" =>
  @Stacks.Duality.derivedPushforward _ _ f
    (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)

set_option quotPrecheck false in
local notation "Rloc[" f "]" =>
  @Stacks.Duality.derivedPushforward _ _ f
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory _)
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory _)

set_option quotPrecheck false in
local notation "DqcLoc[" X "]" =>
  @Stacks.Duality.quasiCoherentDerivedCategory X
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)

set_option quotPrecheck false in
local notation "G[" X "]" =>
  (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor

/-- The comparison isomorphism `schemeDerivedPullbackIsoRingedSpace f` intertwines the counit
of the ringed-space derived adjunction at the standard model with the counit of the scheme-module
derived adjunction `Scheme.Modules.derivedAdjunction f`. -/
@[blueprint "HodgeAtoms.schemeDerivedPullbackIsoRingedSpace_counit"]
theorem schemeDerivedPullbackIsoRingedSpace_counit
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj K) ≫
        (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).counit.app K =
      (Scheme.Modules.derivedAdjunction f).counit.app K := by
  let φ := f.toLRSHom.toShHom
  let Bstd := @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _) inferInstance
  let ringedAdj := @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
  let schemeAdj := Scheme.Modules.derivedAdjunction f
  -- Replace `K` by `Q.obj I` for a K-injective complex `I`.
  obtain ⟨I0, s0, hI, hs⟩ :=
    Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X.toRingedSpace
      ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).objPreimage K)
  let I : CochainComplex X.Modules ℤ := I0
  let s : (@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).objPreimage K ⟶ I := s0
  have : IsIso ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules s).2 hs
  let e : K ≅ (@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).obj I :=
    ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).objObjPreimageIso K).symm ≪≫
      asIso ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).map s)
  -- Reduce from `K` to `Q.obj I` via naturality along the isomorphism `e`.
  suffices hQI :
      (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj (DerivedCategory.Q.obj I)) ≫
          ringedAdj.counit.app (DerivedCategory.Q.obj I) =
        schemeAdj.counit.app (DerivedCategory.Q.obj I) by
    apply (cancel_mono e.hom).mp
    have hnatR :
        Bstd.map (Rstd[f].map e.hom) ≫ ringedAdj.counit.app (DerivedCategory.Q.obj I) =
          ringedAdj.counit.app K ≫ e.hom :=
      ringedAdj.counit.naturality e.hom
    have hnatS :
        L[f].map (Rstd[f].map e.hom) ≫ schemeAdj.counit.app (DerivedCategory.Q.obj I) =
          schemeAdj.counit.app K ≫ e.hom :=
      schemeAdj.counit.naturality e.hom
    have hnatIso :
        L[f].map (Rstd[f].map e.hom) ≫
            (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj (DerivedCategory.Q.obj I)) =
          (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj K) ≫
            Bstd.map (Rstd[f].map e.hom) :=
      (schemeDerivedPullbackIsoRingedSpace f).hom.naturality (Rstd[f].map e.hom)
    calc
      ((schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj K) ≫
          ringedAdj.counit.app K) ≫ e.hom
          = (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj K) ≫
              Bstd.map (Rstd[f].map e.hom) ≫ ringedAdj.counit.app (DerivedCategory.Q.obj I) := by
            rw [Category.assoc, ← hnatR]
      _ = L[f].map (Rstd[f].map e.hom) ≫
            (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj (DerivedCategory.Q.obj I)) ≫
            ringedAdj.counit.app (DerivedCategory.Q.obj I) := by
            rw [← Category.assoc, ← hnatIso, Category.assoc]
      _ = L[f].map (Rstd[f].map e.hom) ≫ schemeAdj.counit.app (DerivedCategory.Q.obj I) := by
            rw [hQI]
      _ = schemeAdj.counit.app K ≫ e.hom := hnatS
  -- At `Q.obj I` with `I` K-injective, `rightDerivedPushforwardUnit f` is an isomorphism.
  let Ih : HomotopyCategory X.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I
  let fI : CochainComplex Y.Modules ℤ :=
    ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let qX := @DerivedCategory.quotientCompQhIso X.Modules _ _ (HasDerivedCategory.standard _)
  let qY := @DerivedCategory.quotientCompQhIso Y.Modules _ _ (HasDerivedCategory.standard _)
  let pullFac := (Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategoryFactors
    (ComplexShape.up ℤ)
  have : IsIso ((@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
      X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _)).app Ih) :=
    @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.isIso_derivedPushforwardUnit_app_of_isKInjective
      X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _) I hI
  have huEq := rightDerivedPushforwardUnit_app f I
  have : IsIso ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) := by
    rw [huEq]
    infer_instance
  apply (cancel_epi (L[f].map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I))).mp
  -- RHS via `Adjunction.derivedε_fac_app`.
  have hRHS :
      L[f].map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) ≫
          schemeAdj.counit.app (DerivedCategory.Q.obj I) =
        α[f].app fI ≫
          DerivedCategory.Q.map
            (((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
              (ComplexShape.up ℤ)).counit.app I) := by
    have : (L[f] ⋙ Rstd[f]).IsLeftDerivedFunctor
        ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α[f] Rstd[f])
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose_spec.1 Rstd[f]
    have : (Rstd[f] ⋙ L[f]).IsRightDerivedFunctor
        (Functor.whiskerRight (Scheme.Modules.rightDerivedPushforwardUnit f) L[f] ≫
          (Functor.associator _ _ _).hom)
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
      Scheme.Modules.rightDerivedPushforward_comp_isRightDerivedFunctor f L[f]
    have : Rstd[f].IsRightDerivedFunctor (Scheme.Modules.rightDerivedPushforwardUnit f)
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
      Scheme.Modules.rightDerivedPushforward_isRightDerivedFunctor f
    exact CategoryTheory.Adjunction.derivedε_fac_app
      ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex (ComplexShape.up ℤ))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
      α[f] (Scheme.Modules.rightDerivedPushforwardUnit f) I
  -- Match the cochain counit of `mapHomologicalComplex` with `mapHomologicalComplexAdjunction`.
  have hcounitEq :
      ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
          (ComplexShape.up ℤ)).counit.app I =
        (Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
          (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction φ)
          (ComplexShape.up ℤ)).counit.app I := by
    ext n
    simp [Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction,
      Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction,
      Scheme.Modules.pullbackPushforwardAdjunction]
    rfl
  -- LHS via naturality, `derivedAdjunction_counit_fac`, and `schemeDerivedPullbackIsoRingedSpace_hom_app_comp`.
  have hnatIsoU :
      L[f].map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) ≫
          (schemeDerivedPullbackIsoRingedSpace f).hom.app (Rstd[f].obj (DerivedCategory.Q.obj I)) =
        (schemeDerivedPullbackIsoRingedSpace f).hom.app (DerivedCategory.Q.obj fI) ≫
          Bstd.map ((Scheme.Modules.rightDerivedPushforwardUnit f).app I) :=
    (schemeDerivedPullbackIsoRingedSpace f).hom.naturality
      ((Scheme.Modules.rightDerivedPushforwardUnit f).app I)
  have hnatRinged :
      Bstd.map (Rstd[f].map (qX.hom.app I)) ≫ ringedAdj.counit.app (DerivedCategory.Q.obj I) =
        ringedAdj.counit.app (DerivedCategory.Qh.obj Ih) ≫ qX.hom.app I :=
    ringedAdj.counit.naturality (qX.hom.app I)
  have hfac :=
    @Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_counit_fac
      X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
      (HasDerivedCategory.standard _) Ih
  have hpushId :
      ((Scheme.Modules.pushforward f).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv.app I = 𝟙 _ := rfl
  have hpullId : pullFac.hom.app fI = 𝟙 _ := rfl
  have hcounitH :
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.homotopyPullbackPushforwardAdjunction φ).counit.app Ih =
        (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
          ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
            (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction φ)
            (ComplexShape.up ℤ)).counit.app I) := rfl
  have hnatQ :
      DerivedCategory.Qh.map ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).map
          ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
            (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction φ)
            (ComplexShape.up ℤ)).counit.app I)) ≫
          qX.hom.app I =
        qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj fI) ≫
          DerivedCategory.Q.map ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
            (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction φ)
            (ComplexShape.up ℤ)).counit.app I) :=
    qX.hom.naturality _
  have hβ :
      (Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison φ).app fI =
        Bstd.map (qY.inv.app fI) ≫
          (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
            X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _) inferInstance).app
              ((HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)).obj fI) ≫
          DerivedCategory.Qh.map (pullFac.hom.app fI) ≫
          qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj fI) := by
    simp only [Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    rfl
  have huEq' :
      (Scheme.Modules.rightDerivedPushforwardUnit f).app I =
        qY.inv.app fI ≫
          (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
            X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _)).app Ih ≫
          Rstd[f].map (qX.hom.app I) := by
    have h1 :
        DerivedCategory.Qh.map (((Scheme.Modules.pushforward f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).inv.app I) ≫
          (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
            X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _)).app Ih =
          (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
            X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _)).app Ih := by
      rw [hpushId, CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    simpa only [Category.assoc] using huEq.trans (congrArg (qY.inv.app fI ≫ ·)
      (by simpa only [Category.assoc] using congrArg (· ≫ Rstd[f].map (qX.hom.app I)) h1))
  rw [hRHS, hcounitEq, ← Category.assoc, hnatIsoU, Category.assoc, huEq']
  simp only [Functor.map_comp, Category.assoc]
  rw [hnatRinged, reassoc_of% hfac, hcounitH, hnatQ]
  have hstep :
      (schemeDerivedPullbackIsoRingedSpace f).hom.app (DerivedCategory.Q.obj fI) ≫
          Bstd.map (qY.inv.app fI) ≫
          (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
            X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _) inferInstance).app
              ((HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)).obj fI) ≫
          qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj fI) =
        α[f].app fI := by
    have hβ' :
        (Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison φ).app fI =
          Bstd.map (qY.inv.app fI) ≫
            (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
              X.toRingedSpace Y.toRingedSpace φ (HasDerivedCategory.standard _)
              (HasDerivedCategory.standard _) inferInstance).app
                ((HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)).obj fI) ≫
            qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj fI) := by
      have hmapIdPull :
          DerivedCategory.Qh.map (pullFac.hom.app fI) ≫
              qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj fI) =
            qX.hom.app (((Scheme.Modules.pullback f).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj fI) := by
        rw [hpullId, CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      rw [hβ, hmapIdPull]
    rw [← hβ']
    exact schemeDerivedPullbackIsoRingedSpace_hom_app_comp f fI
  let counitI := (Stacks.CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction φ)
    (ComplexShape.up ℤ)).counit.app I
  have hfin := congrArg (· ≫ DerivedCategory.Q.map counitI) hstep
  simp only [Category.assoc] at hfin ⊢
  exact hfin

/-- The model comparisons `stdPullbackModelIso f` and `derivedPushforwardModelIso f` are
compatible with the counits of the standard scheme-module derived adjunction and the locally
small derived adjunction `Stacks.Duality.derivedAdjunction f`. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_derivedPushforwardModelIso_counit"]
theorem stdPullbackModelIso_derivedPushforwardModelIso_counit
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    (Stacks.Duality.derivedPullback f).map ((derivedPushforwardModelIso f).hom.app K) ≫
        (Stacks.Duality.derivedAdjunction f).counit.app (G[X].obj K) =
      (stdPullbackModelIso f).inv.app (Rstd[f].obj K) ≫
        G[X].map ((Scheme.Modules.derivedAdjunction f).counit.app K) := by
  have hring :
      (Stacks.Duality.derivedPullback f).map
          ((Stacks.StacksDraft.DerivedModel.derivedPushforwardModelIso f.toLRSHom.toShHom).hom.app K) ≫
        (Stacks.Duality.derivedAdjunction f).counit.app (G[X].obj K) =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
          (Rstd[f].obj K) ≫
        G[X].map ((@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).counit.app K) :=
    Stacks.StacksDraft.DerivedModel.map_derivedPushforwardModelIso_comp_counit
      f.toLRSHom.toShHom K
  have hcounit := schemeDerivedPullbackIsoRingedSpace_counit f K
  have hring' :
      (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
          X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).counit.app K =
        (schemeDerivedPullbackIsoRingedSpace f).inv.app (Rstd[f].obj K) ≫
          (Scheme.Modules.derivedAdjunction f).counit.app K := by
    rw [← hcounit, Iso.inv_hom_id_app_assoc]
  rw [derivedPushforwardModelIso_hom_app f K, stdPullbackModelIso_inv_app f (Rstd[f].obj K),
    hring, hring', Functor.map_comp, Category.assoc]

/-- The scheme derived pushforward base-change map coincides with
`Stacks.CategoryTheory.BaseChange.map` for the standard derived adjunctions. -/
@[blueprint "HodgeAtoms.derivedPushforwardBaseChange_eq_map"]
theorem derivedPushforwardBaseChange_eq_map
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    Stacks.CategoryTheory.BaseChange.map
        (Scheme.Modules.derivedAdjunction f)
        (Scheme.Modules.derivedAdjunction f')
        (Scheme.Modules.derivedPullbackComp f' g)
        (Scheme.Modules.derivedPullbackComp g' f ≪≫
          eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) w)) K =
      (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app K := by
  have habs : ∀ {A B A' B' : Type (u + 1)}
      [Category.{u + 1} A] [Category.{u + 1} B] [Category.{u + 1} A'] [Category.{u + 1} B']
      {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
      {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {P Q : A ⥤ B'}
      (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
      (c₁ : Lg ⋙ Lf' ≅ P) (c₂ : Lf ⋙ Lg' ≅ Q) (p : Q = P)
      (sqIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg') (hsq : sqIso = c₁ ≪≫ eqToIso p.symm ≪≫ c₂.symm)
      (bc : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') (hbc : bc = mateEquiv adjf adjf' sqIso.hom) (M : B),
      Stacks.CategoryTheory.BaseChange.map adjf adjf' c₁ (c₂ ≪≫ eqToIso p) M = bc.app M := by
    intro A B A' B' _ _ _ _ Lf Rf Lf' Rf' Lg Lg' P Q adjf adjf' c₁ c₂ p sqIso hsq bc hbc M
    subst hbc hsq p
    rfl
  exact habs
    (Scheme.Modules.derivedAdjunction f) (Scheme.Modules.derivedAdjunction f')
    (Scheme.Modules.derivedPullbackComp f' g) (Scheme.Modules.derivedPullbackComp g' f)
    (congrArg (fun j : X' ⟶ Y => L[j]) w)
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPullbackSquareIso_eq_comp f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g g' ⟨w⟩) K

/-- Abstract compatibility of a square composite isomorphism with comparisons: if the two
identifications of the composites around a commutative square are compatible with a comparison
`cdiag`, then the square composite isomorphism is compatible with the comparisons around the
square. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_square_compat_aux"]
theorem stdPullbackModelIso_square_compat_aux
    {I : Type u}
    {C_Y C_X C_Y' C_X' D_Y D_X D_Y' D_X' : Type (u + 1)}
    [Category.{u + 1} C_Y] [Category.{u + 1} C_X]
    [Category.{u + 1} C_Y'] [Category.{u + 1} C_X']
    [Category.{u} D_Y] [Category.{u} D_X]
    [Category.{u} D_Y'] [Category.{u} D_X']
    (QY : C_Y ⥤ D_Y) (QX : C_X ⥤ D_X) (QY' : C_Y' ⥤ D_Y') (QX' : C_X' ⥤ D_X')
    (Lf : C_Y ⥤ C_X) (Lg : C_Y ⥤ C_Y') (Lf' : C_Y' ⥤ C_X') (Lg' : C_X ⥤ C_X')
    (Pf : D_Y ⥤ D_X) (Pg : D_Y ⥤ D_Y') (Pf' : D_Y' ⥤ D_X') (Pg' : D_X ⥤ D_X')
    (Ldiag : I → C_Y ⥤ C_X') (Pdiag : I → D_Y ⥤ D_X')
    (cf : QY ⋙ Pf ⟶ Lf ⋙ QX) (cg : QY ⋙ Pg ⟶ Lg ⋙ QY')
    (cf' : QY' ⋙ Pf' ⟶ Lf' ⋙ QX') (cg' : QX ⋙ Pg' ⟶ Lg' ⋙ QX')
    (cdiag : ∀ i, QY ⋙ Pdiag i ⟶ Ldiag i ⋙ QX')
    {i j : I} (e : i = j)
    (αL : Lf ⋙ Lg' ≅ Ldiag i) (βL : Lg ⋙ Lf' ≅ Ldiag j)
    (αP : Pf ⋙ Pg' ≅ Pdiag i) (βP : Pg ⋙ Pf' ≅ Pdiag j)
    (M : C_Y)
    (hα : αP.hom.app (QY.obj M) ≫ (cdiag i).app M =
      Pg'.map (cf.app M) ≫ cg'.app (Lf.obj M) ≫ QX'.map (αL.hom.app M))
    (hβ : βP.hom.app (QY.obj M) ≫ (cdiag j).app M =
      Pf'.map (cg.app M) ≫ cf'.app (Lg.obj M) ≫ QX'.map (βL.hom.app M)) :
    (Stacks.AffineProjectionFormula.squareCompositeIso
        (αP ≪≫ eqToIso (congrArg Pdiag e)) βP).hom.app (QY.obj M) ≫
      Pf'.map (cg.app M) ≫ cf'.app (Lg.obj M) =
    Pg'.map (cf.app M) ≫ cg'.app (Lf.obj M) ≫
      QX'.map ((Stacks.AffineProjectionFormula.squareCompositeIso
        (αL ≪≫ eqToIso (congrArg Ldiag e)) βL).hom.app M) := by
  subst e
  exact Stacks.CategoryTheory.BaseChange.squareCompositeIso_comparison
    cg cg' cf cf' βP (αP ≪≫ Iso.refl _) βL (αL ≪≫ Iso.refl _) (cdiag i) M hβ
    (by simpa [Category.assoc] using hα)

/-- Cancellation of an isomorphism on the right of a mapped equality. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_cancel_aux"]
theorem stdPullbackModelIso_cancel_aux
    {C₁ D₁ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u} D₁]
    (Q : C₁ ⥤ D₁) {A B : C₁} (e : A ≅ B) {Z : D₁}
    (u : Z ⟶ Q.obj B) (v : Z ⟶ Q.obj A)
    (h : v = u ≫ Q.map e.inv) :
    u = v ≫ Q.map e.hom := by
  rw [h, Category.assoc, ← Q.map_comp, e.inv_hom_id, Q.map_id, Category.comp_id]

/-- Componentwise compatibility of the inverse derived pullback model comparison with
composition. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_comp_inv_aux"]
theorem stdPullbackModelIso_comp_inv_aux
    {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (M : @DerivedCategory C.Modules _ _ (HasDerivedCategory.standard _)) :
    (Stacks.Duality.derivedPullbackCompIso p q).hom.app (G[C].obj M) ≫
        (stdPullbackModelIso (p ≫ q)).inv.app M =
      (Stacks.Duality.derivedPullback p).map ((stdPullbackModelIso q).inv.app M) ≫
        (stdPullbackModelIso p).inv.app (L[q].obj M) ≫
        G[A].map ((Scheme.Modules.derivedPullbackComp p q).hom.app M) := by
  simpa only [Category.assoc, Functor.comp_obj, Iso.app_hom] using
    stdPullbackModelIso_cancel_aux G[A]
      ((Scheme.Modules.derivedPullbackComp p q).app M)
      ((Stacks.Duality.derivedPullbackCompIso p q).hom.app (G[C].obj M) ≫
        (stdPullbackModelIso (p ≫ q)).inv.app M)
      ((Stacks.Duality.derivedPullback p).map ((stdPullbackModelIso q).inv.app M) ≫
        (stdPullbackModelIso p).inv.app (L[q].obj M))
      (by
        simpa only [Category.assoc, Functor.comp_obj, Iso.app_inv] using
          stdPullbackModelIso_inv_comp p q M)

/-- Compatibility of `stdPullbackModelIso` with the pullback-composite square of a commutative
square of schemes. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_square_compat"]
theorem stdPullbackModelIso_square_compat
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
    (N : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard _)) :
    (Stacks.AffineProjectionFormula.squareCompositeIso
        (Stacks.Duality.derivedPullbackCompIso g' f ≪≫
          eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w))
        (Stacks.Duality.derivedPullbackCompIso f' g)).hom.app (G[Y].obj N) ≫
        (Stacks.Duality.derivedPullback f').map ((stdPullbackModelIso g).inv.app N) ≫
        (stdPullbackModelIso f').inv.app (L[g].obj N) =
      (Stacks.Duality.derivedPullback g').map ((stdPullbackModelIso f).inv.app N) ≫
        (stdPullbackModelIso g').inv.app (L[f].obj N) ≫
        G[X'].map ((Stacks.AffineProjectionFormula.squareCompositeIso
          (Scheme.Modules.derivedPullbackComp g' f ≪≫
            eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) w))
          (Scheme.Modules.derivedPullbackComp f' g)).hom.app N) := by
  have hcomp : ∀ {a b : X' ⟶ Y} (e : a = b)
      (M : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard _)),
      (eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) e)).hom.app
          (G[Y].obj M) ≫ (stdPullbackModelIso b).inv.app M =
        (stdPullbackModelIso a).inv.app M ≫
          G[X'].map ((eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) e)).hom.app M) := by
    intro a b e M
    cases e
    have hP : (eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) (rfl : a = a))).hom.app
        (G[Y].obj M) = 𝟙 _ := by
      rw [eqToIso_refl]
      rfl
    have hL : (eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) (rfl : a = a))).hom.app M = 𝟙 _ := by
      rw [eqToIso_refl]
      rfl
    rw [hP, hL, Category.id_comp]
    exact (Category.comp_id ((stdPullbackModelIso a).inv.app M)).symm.trans
      (congrArg (fun k => (stdPullbackModelIso a).inv.app M ≫ k) (G[X'].map_id _).symm)
  have h₂ :
      (Stacks.Duality.derivedPullbackCompIso g' f ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w)).hom.app
          (G[Y].obj N) ≫ (stdPullbackModelIso (f' ≫ g)).inv.app N =
        (Stacks.Duality.derivedPullback g').map ((stdPullbackModelIso f).inv.app N) ≫
          (stdPullbackModelIso g').inv.app (L[f].obj N) ≫
            G[X'].map ((Scheme.Modules.derivedPullbackComp g' f ≪≫
              eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) w)).hom.app N) := by
    simp only [Iso.trans_hom, NatTrans.comp_app]
    rw [Category.assoc]
    have hL := stdPullbackModelIso_comp_inv_aux g' f N
    rw [hcomp w N, ← Category.assoc, hL]
    simp only [Category.assoc]
    rw [← Functor.map_comp]
  as_aux_lemma =>
    exact Stacks.CategoryTheory.BaseChange.squareCompositeIso_comparison
      (pf := L[g]) (pf' := L[g']) (pg := L[f]) (pg' := L[f'])
      (Lf := Stacks.Duality.derivedPullback g)
      (Lf' := Stacks.Duality.derivedPullback g')
      (Lg := Stacks.Duality.derivedPullback f)
      (Lg' := Stacks.Duality.derivedPullback f')
      (QS := G[Y]) (QX := G[Y']) (QS' := G[X]) (QX' := G[X'])
      (L := Stacks.Duality.derivedPullback (f' ≫ g))
      (p := L[f' ≫ g])
      (cf := (stdPullbackModelIso g).inv) (cf' := (stdPullbackModelIso g').inv)
      (cg := (stdPullbackModelIso f).inv) (cg' := (stdPullbackModelIso f').inv)
      (Stacks.Duality.derivedPullbackCompIso f' g)
      (Stacks.Duality.derivedPullbackCompIso g' f ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w))
      (Scheme.Modules.derivedPullbackComp f' g)
      (Scheme.Modules.derivedPullbackComp g' f ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) w))
      (c := (stdPullbackModelIso (f' ≫ g)).inv) (K := N)
      (stdPullbackModelIso_comp_inv_aux f' g N) h₂

/-- Compatibility of `derivedPushforwardModelIso` and `stdPullbackModelIso` with the derived
base-change maps for an arbitrary commutative square of schemes and an arbitrary complex in the
standard derived category. -/
@[blueprint "HodgeAtoms.derivedPushforwardModelIso_baseChange_ambient"]
theorem derivedPushforwardModelIso_baseChange_ambient
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    (Stacks.Duality.derivedPullback g).map ((derivedPushforwardModelIso f).hom.app K) ≫
        Stacks.CategoryTheory.BaseChange.map
          (Stacks.Duality.derivedAdjunction f)
          (Stacks.Duality.derivedAdjunction f')
          (Stacks.Duality.derivedPullbackCompIso f' g)
          (Stacks.Duality.derivedPullbackCompIso g' f ≪≫
            eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w))
          (G[X].obj K) ≫
        Rloc[f'].map ((stdPullbackModelIso g').inv.app K) =
      (stdPullbackModelIso g).inv.app (Rstd[f].obj K) ≫
        G[Y'].map ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app K) ≫
        (derivedPushforwardModelIso f').hom.app (L[g'].obj K) := by
  have hmain := Stacks.CategoryTheory.BaseChange.map_factorization
    (Scheme.Modules.derivedAdjunction f) (Scheme.Modules.derivedAdjunction f')
    (Stacks.Duality.derivedAdjunction f) (Stacks.Duality.derivedAdjunction f')
    (Scheme.Modules.derivedPullbackComp f' g)
    (Scheme.Modules.derivedPullbackComp g' f ≪≫
      eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) w))
    (Stacks.Duality.derivedPullbackCompIso f' g)
    (Stacks.Duality.derivedPullbackCompIso g' f ≪≫
      eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w))
    (stdPullbackModelIso g).inv (stdPullbackModelIso g').inv
    (stdPullbackModelIso f).inv (stdPullbackModelIso f').inv
    (derivedPushforwardModelIso f).hom (derivedPushforwardModelIso f').hom K
    (stdPullbackModelIso_derivedPushforwardModelIso_counit f)
    (stdPullbackModelIso_derivedPushforwardModelIso_counit f')
    (stdPullbackModelIso_square_compat f f' g g' w)
  exact hmain.trans (congrArg
    (fun u => (stdPullbackModelIso g).inv.app (Rstd[f].obj K) ≫ G[Y'].map u ≫
      (derivedPushforwardModelIso f').hom.app (L[g'].obj K))
    (derivedPushforwardBaseChange_eq_map f f' g g' w K))

/-- Compatibility of `derivedPushforwardModelIso` and `stdPullbackModelIso` with the
quasi-coherent derived base-change map `Stacks.Duality.quasiCoherentDerivedBaseChange` for an
arbitrary commutative square of schemes and an arbitrary complex with quasi-coherent cohomology. -/
@[blueprint "HodgeAtoms.derivedPushforwardModelIso_baseChange_compat"]
theorem derivedPushforwardModelIso_baseChange_compat
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
    (hpushg' : ∀ (K : DqcLoc[X']) (i : ℤ),
      ((@DerivedCategory.homologyFunctor X.Modules _ _
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X) i).obj
        (Rloc[g'].obj K.obj)).IsQuasicoherent)
    (hpushf : ∀ (K : DqcLoc[X]) (i : ℤ),
      ((@DerivedCategory.homologyFunctor Y.Modules _ _
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y) i).obj
        (Rloc[f].obj K.obj)).IsQuasicoherent)
    (hpushf' : ∀ (K : DqcLoc[X']) (i : ℤ),
      ((@DerivedCategory.homologyFunctor Y'.Modules _ _
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y') i).obj
        (Rloc[f'].obj K.obj)).IsQuasicoherent)
    (hpushg : ∀ (K : DqcLoc[Y']) (i : ℤ),
      ((@DerivedCategory.homologyFunctor Y.Modules _ _
          (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y) i).obj
        (Rloc[g].obj K.obj)).IsQuasicoherent)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent) :
    let M : DqcLoc[X] :=
      ⟨G[X].obj K, Stacks.Duality.derivedCategoryB_schemeModulesComparison_obj K hK⟩
    (Stacks.Duality.derivedPullback g).map ((derivedPushforwardModelIso f).hom.app K) ≫
        ((Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
          hpushg' hpushf hpushf' hpushg
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g') w).app M).hom ≫
        Rloc[f'].map ((stdPullbackModelIso g').inv.app K) =
      (stdPullbackModelIso g).inv.app (Rstd[f].obj K) ≫
        G[Y'].map ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app K) ≫
        (derivedPushforwardModelIso f').hom.app (L[g'].obj K) := by
  intro M
  let E₁ : Stacks.Duality.derivedPullback g ⋙ Stacks.Duality.derivedPullback f' ≅
      Stacks.Duality.derivedPullback (f' ≫ g) :=
    Stacks.Duality.derivedPullbackCompIso f' g
  let E₂ : Stacks.Duality.derivedPullback f ⋙ Stacks.Duality.derivedPullback g' ≅
      Stacks.Duality.derivedPullback (f' ≫ g) :=
    Stacks.Duality.derivedPullbackCompIso g' f ≪≫
      eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) w)
  have hqc :
      ((Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
          hpushg' hpushf hpushf' hpushg
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g') w).app M).hom =
        Stacks.CategoryTheory.BaseChange.map
          (Stacks.Duality.derivedAdjunction f)
          (Stacks.Duality.derivedAdjunction f') E₁ E₂ M.obj := by
    let adjfQC := Stacks.Duality.quasiCoherentDerivedAdjunction f
      (Stacks.Duality.isQuasicoherent_homology_derivedPullback' f) hpushf
    let adjf'QC := Stacks.Duality.quasiCoherentDerivedAdjunction f'
      (Stacks.Duality.isQuasicoherent_homology_derivedPullback' f') hpushf'
    let qcMap := Stacks.CategoryTheory.BaseChange.map adjfQC adjf'QC
      (Stacks.Duality.quasiCoherentDerivedPullbackCompIso f' g)
      (Stacks.Duality.quasiCoherentDerivedPullbackCompIso g' f ≪≫
        Stacks.Duality.quasiCoherentDerivedPullbackCongr w) M
    have hqce :
        (Stacks.Duality.quasiCoherentDerivedBaseChange g' f' f g
          hpushg' hpushf hpushf' hpushg
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g)
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' g') w).app M = qcMap := by
      rw [Stacks.Duality.quasiCoherentDerivedBaseChange_eq_twoSquare]
      rfl
    rw [hqce]
    apply ((Stacks.Duality.derivedAdjunction f').homEquiv
      ((Stacks.Duality.derivedPullback g).obj (Rloc[f].obj M.obj))
      ((Stacks.Duality.derivedPullback g').obj M.obj)).symm.injective
    have hR :
        ((Stacks.Duality.derivedAdjunction f').homEquiv
          ((Stacks.Duality.derivedPullback g).obj (Rloc[f].obj M.obj))
          ((Stacks.Duality.derivedPullback g').obj M.obj)).symm
          (Stacks.CategoryTheory.BaseChange.map
            (Stacks.Duality.derivedAdjunction f)
            (Stacks.Duality.derivedAdjunction f') E₁ E₂ M.obj) =
          E₁.hom.app (Rloc[f].obj M.obj) ≫ E₂.inv.app (Rloc[f].obj M.obj) ≫
            (Stacks.Duality.derivedPullback g').map
              ((Stacks.Duality.derivedAdjunction f).counit.app M.obj) :=
      Stacks.CategoryTheory.BaseChange.homEquiv_symm_map
        (Stacks.Duality.derivedAdjunction f) (Stacks.Duality.derivedAdjunction f') E₁ E₂ M.obj
    have hL :
        ((Stacks.Duality.derivedAdjunction f').homEquiv
          ((Stacks.Duality.derivedPullback g).obj (Rloc[f].obj M.obj))
          ((Stacks.Duality.derivedPullback g').obj M.obj)).symm qcMap.hom =
          E₁.hom.app (Rloc[f].obj M.obj) ≫ E₂.inv.app (Rloc[f].obj M.obj) ≫
            (Stacks.Duality.derivedPullback g').map
              ((Stacks.Duality.derivedAdjunction f).counit.app M.obj) := by
      have hsymmQC :
          (Stacks.Duality.derivedPullback f').map qcMap.hom ≫
              (Stacks.Duality.derivedAdjunction f').counit.app
                ((Stacks.Duality.derivedPullback g').obj M.obj) =
            ((adjf'QC.homEquiv _ _).symm qcMap).hom := by
        have hc := Stacks.Duality.counit_comm_quasiCoherentDerivedAdjunction f'
          (Stacks.Duality.isQuasicoherent_homology_derivedPullback' f') hpushf'
          ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)
        have hc' :
            (adjf'QC.counit.app ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)).hom =
              (Stacks.Duality.derivedAdjunction f').counit.app
                ((Stacks.Duality.derivedPullback g').obj M.obj) := by
          have h1 :
              (𝟙 _ : (Stacks.Duality.derivedPullback f').obj
                  (Rloc[f'].obj ((Stacks.Duality.derivedPullback g').obj M.obj)) ⟶ _) ≫
                (adjf'QC.counit.app ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)).hom =
              (Stacks.Duality.derivedPullback f').map
                (𝟙 _ : Rloc[f'].obj ((Stacks.Duality.derivedPullback g').obj M.obj) ⟶ _) ≫
                (Stacks.Duality.derivedAdjunction f').counit.app
                  ((Stacks.Duality.derivedPullback g').obj M.obj) := hc
          have hL1 :
              (𝟙 _ : (Stacks.Duality.derivedPullback f').obj
                  (Rloc[f'].obj ((Stacks.Duality.derivedPullback g').obj M.obj)) ⟶ _) ≫
                (adjf'QC.counit.app ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)).hom =
              (adjf'QC.counit.app ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)).hom :=
            @Category.id_comp (@DerivedCategory X'.Modules _ _
              (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X')) _ _ _ _
          have hR1 :
              (Stacks.Duality.derivedPullback f').map
                (𝟙 _ : Rloc[f'].obj ((Stacks.Duality.derivedPullback g').obj M.obj) ⟶ _) ≫
                (Stacks.Duality.derivedAdjunction f').counit.app
                  ((Stacks.Duality.derivedPullback g').obj M.obj) =
              (Stacks.Duality.derivedAdjunction f').counit.app
                ((Stacks.Duality.derivedPullback g').obj M.obj) := by
            rw [(Stacks.Duality.derivedPullback f').map_id]
            exact @Category.id_comp (@DerivedCategory X'.Modules _ _
              (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X')) _ _ _ _
          exact hL1.symm.trans (h1.trans hR1)
        rw [Adjunction.homEquiv_counit]
        change _ = (Stacks.Duality.derivedPullback f').map qcMap.hom ≫
          (adjf'QC.counit.app ((Stacks.Duality.quasiCoherentDerivedPullback' g').obj M)).hom
        rw [hc']
      rw [Adjunction.homEquiv_counit, hsymmQC, Stacks.CategoryTheory.BaseChange.homEquiv_symm_map]
      have hcF := Stacks.Duality.counit_comm_quasiCoherentDerivedAdjunction f
        (Stacks.Duality.isQuasicoherent_homology_derivedPullback' f) hpushf M
      have hcF' : (adjfQC.counit.app M).hom = (Stacks.Duality.derivedAdjunction f).counit.app M.obj := by
        have h1 :
            (𝟙 _ : (Stacks.Duality.derivedPullback f).obj (Rloc[f].obj M.obj) ⟶ _) ≫
              (adjfQC.counit.app M).hom =
            (Stacks.Duality.derivedPullback f).map (𝟙 _ : Rloc[f].obj M.obj ⟶ _) ≫
              (Stacks.Duality.derivedAdjunction f).counit.app M.obj := hcF
        have hL1 :
            (𝟙 _ : (Stacks.Duality.derivedPullback f).obj (Rloc[f].obj M.obj) ⟶ _) ≫
              (adjfQC.counit.app M).hom = (adjfQC.counit.app M).hom :=
          @Category.id_comp (@DerivedCategory X.Modules _ _
            (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)) _ _ _ _
        have hR1 :
            (Stacks.Duality.derivedPullback f).map (𝟙 _ : Rloc[f].obj M.obj ⟶ _) ≫
              (Stacks.Duality.derivedAdjunction f).counit.app M.obj =
            (Stacks.Duality.derivedAdjunction f).counit.app M.obj := by
          rw [(Stacks.Duality.derivedPullback f).map_id]
          exact @Category.id_comp (@DerivedCategory X.Modules _ _
            (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X)) _ _ _ _
        exact hL1.symm.trans (h1.trans hR1)
      simp only [ObjectProperty.FullSubcategory.comp_hom, Iso.trans_inv, NatTrans.comp_app,
        Category.assoc, E₁, E₂,
        Stacks.Duality.quasiCoherentDerivedPullbackCompIso_hom_app_hom,
        Stacks.Duality.quasiCoherentDerivedPullbackCompIso_inv_app_hom,
        Stacks.Duality.quasiCoherentDerivedPullbackCongr_inv_app_hom]
      have hcongrInv : ∀ {h₁ h₂ : X' ⟶ Y} (e : h₁ = h₂),
          (eqToIso (congrArg (fun j : X' ⟶ Y => Stacks.Duality.derivedPullback j) e)).inv.app
            (Rloc[f].obj M.obj) =
          eqToHom (congrArg (fun h : X' ⟶ Y =>
            (Stacks.Duality.derivedPullback h).obj (Rloc[f].obj M.obj))
            e.symm) := by
        intro h₁ h₂ e
        subst e
        rfl
      rw [hcongrInv w]
      congr 3
      change (Stacks.Duality.derivedPullback g').map (adjfQC.counit.app M).hom = _
      rw [hcF']
    exact hL.trans hR.symm
  rw [hqc]
  exact derivedPushforwardModelIso_baseChange_ambient f f' g g' w K

end HodgeAtoms
