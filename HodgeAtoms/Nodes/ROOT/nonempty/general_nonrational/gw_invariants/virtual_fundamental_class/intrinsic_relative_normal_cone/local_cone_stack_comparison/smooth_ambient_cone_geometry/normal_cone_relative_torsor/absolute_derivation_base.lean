module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.absolute_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.flat_map_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.absolute_square_base

public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero comparison of the relative cotangent map of a smooth ambient map
`q : P' ⟶ P` carries the absolute derivation of `P'` relative to the stack `P` to the
corresponding derivation. -/
theorem cotangentAbsoluteDerivationSquareBase
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω' : P'.Modules) (Ωq : P'.Modules)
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
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P'))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p'
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS
          (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p')
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶
        @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P)
          (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
          (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P))
          (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
            (S := schemeStack P) (f := schemeStackMap q)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
            (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P')
        (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS
        (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q)
        (schemeStackMap (𝟙 P')) p
        (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p')
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a)
        (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
          (S := schemeStack P) (f := schemeStackMap q)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))
          (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (hΩmapq :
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
        Ω' Ωq model' modelq μq Ωmapq)
    (k : S.toSchPseudofunctor ⟶
      (schemeStack (Spec (.of (ULift.{0} ℤ)))).toSchPseudofunctor)
    (k' : (schemeStack P).toSchPseudofunctor ⟶
      (schemeStack (Spec (.of (ULift.{0} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ schemeStackMap q ≫ k')
    (tP' : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ω')
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (htP' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S)
        (f := p') hP' hS a
      let Z := Spec (.of (ULift.{0} ℤ))
      let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
      let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
      let hZa := hZ.isAlgebraicStack
      let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
        (S := schemeStack Z) (f := f_abs) hP' hZa hZa.nonempty_smoothAtlas.some
      let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z)
        (schemeStack P') S hP' hP' hZa hS f_abs p'
        (𝟙 (schemeStack P').toSchPseudofunctor) k ecell Aabs A' locP' locP').val
      let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z)
        hP' hZ f_abs Aabs locP'
      let Labs := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P')
        (schemeStack Z) f_abs hP' hZa Aabs locP'
      let μet := presIso.hom ≫
        (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs ≫ desc
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P' Z (Iso.refl _)
        (specULiftZIsTerminal.from P') locP').exists.choose
      let gabs := (schemeEtaleZariskiModulePresheafMap
        ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
      ∀ (U : P'.Opens) (x : Γ(P', U)),
        model'.hom.app (op U) (ULift.up (tP'.app U
            ((P'.universalDerivation (ULift.{0} ℤ)).d x))) =
          gabs.app (op U) (babs.hom.app (op U)
            (ULift.up ((P'.universalDerivation (ULift.{0} ℤ)).d x))))
    (htq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
        (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Z := Spec (.of (ULift.{0} ℤ))
      let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
      let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
      let hZa := hZ.isAlgebraicStack
      let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
        (S := schemeStack Z) (f := f_abs) hP' hZa hZa.nonempty_smoothAtlas.some
      let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z)
        (schemeStack P') (schemeStack P) hP' hP' hZa hArtinP f_abs (schemeStackMap q)
        (𝟙 (schemeStack P').toSchPseudofunctor) k' ecell' Aabs AQ locP' locP').val
      let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z)
        hP' hZ f_abs Aabs locP'
      let Labs := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P')
        (schemeStack Z) f_abs hP' hZa Aabs locP'
      let μet := presIso.hom ≫
        (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs ≫ desc
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P' Z (Iso.refl _)
        (specULiftZIsTerminal.from P') locP').exists.choose
      let gabs := (schemeEtaleZariskiModulePresheafMap
        ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
      ∀ (U : P'.Opens) (x : Γ(P', U)),
        modelq.hom.app (op U) (ULift.up (tq.app U
            ((P'.universalDerivation (ULift.{0} ℤ)).d x))) =
          gabs.app (op U) (babs.hom.app (op U)
            (ULift.up ((P'.universalDerivation (ULift.{0} ℤ)).d x))))
    :
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    ∀ (U : P'.Opens) (x : Γ(P', U)),
      Ωmapq.app ((Opens.map (show P' ⟶ P' from 𝟙 P').base).obj U)
          (Scheme.Hom.pullbackSections (show P' ⟶ P' from 𝟙 P') Ω' U
            (tP'.app U ((P'.universalDerivation (ULift.{0} ℤ)).d x))) =
        tq.app ((Opens.map (show P' ⟶ P' from 𝟙 P').base).obj U)
          ((P'.universalDerivation (ULift.{0} ℤ)).d
            ((show P' ⟶ P' from 𝟙 P').app U x)) := by
  intro U x
  obtain ⟨c, φ, hφ, hsq, hc⟩ := absoluteCotangentSquareBaseValue
    hS p p' q overS a atlasP k k' ecell ecell'
  have hsq' := hμq.symm ▸ hsq
  exact @IsFlatDegreeZeroMap.natural P' P' (show P' ⟶ P' from 𝟙 P') inferInstance locP' locP'
    _ _ _ _ _ _ _ _ model' _ modelq _ _ _ Ωmapq φ hΩmapq hφ _ _ hsq' U
    _ _ _ _ (htP' U x) (hc U x)
    (htq ((Opens.map (show P' ⟶ P' from 𝟙 P').base).obj U)
      ((show P' ⟶ P' from 𝟙 P').app U x))

end HodgeAtoms.Stack

