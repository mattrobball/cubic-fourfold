module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.chart_derivation_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_law_of_absolute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.differential_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t

public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The absolute derivation map `tq : Ω_{P'/ℤ} ⟶ Ωq` exists and satisfies both the model
compatibility property and the chart conormal differential law. -/
theorem torsor_factor_theta
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' U' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i' : U' ⟶ P') [IsClosedImmersion i']
    (q : P' ⟶ P) [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω' : P'.Modules) (Ωq : P'.Modules)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q) (schemeStackMap (𝟙 P')) p (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (hΩmapq :
      Ωmapq = ((@flatSchemeDegreeZeroComparison P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP') Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose)
    (d' : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ω')
    (_chartLaw' :
      @IsSmoothChartConormalDifferential S hS P' U' p'
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) a locP' i' _ Ω' model' d') :
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    ∃ tq : P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq,
      (let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
       let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
       let Z := Spec (.of (ULift.{0} ℤ))
       let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
       let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
       let hZalg := hZ.isAlgebraicStack
       let aZ := hZalg.nonempty_smoothAtlas.some
       let Aabs := @RelativeDmCotangentPresentation.ofSmoothAtlas
         (schemeStack P') (schemeStack Z) f_abs hP' hZalg aZ
       let Labs := @RelativeDmCotangentPresentation.cotangentObject
         (schemeStack P') (schemeStack Z) f_abs hP' hZalg Aabs locP'
       let A := RelativeDmCotangentPresentation.ofSmoothAtlas
         (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
       let hterm := (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose
       let ecell := (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose_spec.some
       let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z)
         (schemeStack P') (schemeStack P) hP' hP' hZalg hArtinP f_abs (schemeStackMap q)
         (𝟙 (schemeStack P').toSchPseudofunctor) hterm ecell Aabs A locP' locP').val
       let ι := dmDerivedPullbackIdentityIso (schemeStack P') hP'
       let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z)
         hP' hZ f_abs Aabs locP'
       let μet := presIso.hom ≫ ι.inv.app Labs ≫ desc
       let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P' Z (Iso.refl _)
         (specULiftZIsTerminal.from P') locP').exists.choose
       let gabs := (schemeEtaleZariskiModulePresheafMap
         ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
       letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
       ∀ (U : P'.Opens) (x : Γ(P', U)),
         modelq.hom.app (op U) (ULift.up (tq.app U
             ((P'.universalDerivation (ULift.{0} ℤ)).d x))) =
           gabs.app (op U) (babs.hom.app (op U)
             (ULift.up ((P'.universalDerivation (ULift.{0} ℤ)).d x)))) ∧
      d' ≫ (Scheme.Modules.pullback i').map
          ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq) =
        (ExistsUnique.exists
          (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i')).choose ≫
          (Scheme.Modules.pullback i').map tq := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  have hP' : IsDeligneMumford (schemeStack P') :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
  let hp'True : IsRepresentableWith (fun _ _ _ => True) p' :=
    ⟨_hp'.1, _hp'.2.1, fun T t => ⟨(_hp'.2.2 T t).choose, trivial⟩⟩
  obtain ⟨tP', hlaw', htP'⟩ :=
    smoothChartConormalLawOfAbsolute hS p' _hp' hp'True a i' Ω' model'
  have hd' := smoothChartConormalDifferentialUnique hS p' hP' _hp' a i' Ω' _hΩ' model'
    _chartLaw' hlaw'
  obtain ⟨tq, htq⟩ := HodgeAtoms.Stack.smoothChartAbsoluteDerivationExistsT
    (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P))
    (schemeStackMap q)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
    ((algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)).diagonal P' (schemeStackMap q))
    atlasP Ωq modelq
  have hΩmapq' :
      @IsFlatDegreeZeroMap P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p'
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p')
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP')
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P)
          (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
          (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P))
          (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
            (S := schemeStack P) (f := schemeStackMap q)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
            (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
        Ω' Ωq model' modelq μq Ωmapq := by
    subst hΩmapq
    exact HodgeAtoms.Stack.isFlatDegreeZeroMap_chosen (locX := locP') (locY := locP')
      (𝟙 P') inferInstance _ _ Ω' Ωq model' modelq μq
  have hmap : tP' ≫ (Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq = tq :=
    HodgeAtoms.Stack.tP'_comp_pullbackId_inv_OmegaMapq_eq_tq hS p p' q overS a atlasP
      Ω' Ωq model' modelq μq hμq Ωmapq hΩmapq'
      (smoothChartAbsoluteDerivationTerminal p').choose
      (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose
      (smoothChartAbsoluteDerivationTerminal p').choose_spec.some
      (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose_spec.some
      tP' tq htP' htq
  refine ⟨tq, htq, ?_⟩
  rw [hd', Category.assoc, ← Functor.map_comp, hmap]

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
