module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.absolute_cotangent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.flat_map_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.absolute_flat_value

public section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The commutative square of absolute and relative cotangent maps, together with the value of
the degree-zero comparison of its absolute edge on differentials of functions. -/
theorem absoluteCotangentSquareValue
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P P' : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (k k' : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P).toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k') :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
    let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S hP hP' hS hS p p'
      (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm)
      A A' locP locP').val
    let Z := Spec (.of (ULift.{u} ℤ))
    let f : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
      schemeStackMap (specULiftZIsTerminal.from P)
    let f' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
      schemeStackMap (specULiftZIsTerminal.from P')
    let g : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
      schemeStackMap q
    let idZ : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := 𝟙 _
    let idP : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := 𝟙 _
    let idP' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    let hZa := hZ.isAlgebraicStack
    let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
      (S := schemeStack Z) (f := f) hP hZa hZa.nonempty_smoothAtlas.some
    let Aabs' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
      (S := schemeStack Z) (f := f') hP' hZa hZa.nonempty_smoothAtlas.some
    let presP := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f Aabs locP
    let presP' := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP' hZ f' Aabs' locP'
    let descP := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
      hP hP hZa hS f p idP k ecell Aabs A locP locP).val
    let descP' := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S
      hP' hP' hZa hS f' p' idP' k' ecell' Aabs' A' locP' locP').val
    let Labs := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f hP hZa Aabs locP)
    let Labs' := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f' hP' hZa Aabs' locP')
    let μet := presP.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app Labs ≫ descP
    let μet' := presP'.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs' ≫ descP'
    let K0 := @dmEtaleCotangentComplex (schemeStack P) (schemeStack Z) f hP hZ locP
    let L0 := @dmEtaleCotangentComplex (schemeStack P') (schemeStack Z) f' hP' hZ locP'
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
      (specULiftZIsTerminal.from P) locP).exists.choose
    let babs' := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
      (specULiftZIsTerminal.from P') locP').exists.choose
    ∃ (c : (dmStackDerivedPullback g hP hP').obj K0 ⟶ L0)
      (φ : (Scheme.Modules.pullback q).obj (P.relativeDifferentials (ULift.{u} ℤ)) ⟶
        P'.relativeDifferentials (ULift.{u} ℤ)),
      IsFlatDegreeZeroMap q inferInstance K0 L0 (P.relativeDifferentials (ULift.{u} ℤ))
        (P'.relativeDifferentials (ULift.{u} ℤ)) babs babs' c φ ∧
      (dmStackDerivedPullback g hP hP').map μet ≫ μ = c ≫ μet' ∧
      ∀ (U : P.Opens) (x : Γ(P, U)),
        φ.app ((Opens.map q.base).obj U) (q.pullbackSections (P.relativeDifferentials (ULift.{u} ℤ)) U
          ((P.universalDerivation (ULift.{u} ℤ)).d x)) =
        (P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x) := by
  obtain ⟨δ, hsq⟩ := absoluteCotangentSquare hS p p' q overS a k k' ecell ecell'
  obtain ⟨φ, hφ, hv⟩ := IsFlatDegreeZeroMap.exists_value q inferInstance _ _ _ _ _ _ _
    (absoluteFlatValue (ULift.{u} ℤ) (ULift.{u} ℤ)
      (specULiftZIsTerminal.from P) (specULiftZIsTerminal.from P') q (locP := locP) (locQ := locP')
      (inducedEtaleRingedToposMorphism (𝟙 (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
        (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)) δ)
  exact ⟨_, φ, hφ, hsq, hv⟩

set_option cleanup.letToHave false in

/-- The degree-zero comparison of the relative cotangent map of a smooth morphism of ambient
schemes carries the absolute derivation of the target to that of the source. -/
@[blueprint "cotangent_absolute_derivation_square"]
theorem cotangentAbsoluteDerivationSquare
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P P' : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (k k' : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P).toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k')
    (tP : letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
      P.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω)
    (tP' : letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω')
    (htP :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
     let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
       hP hP hZ.isAlgebraicStack hS f_abs p (𝟙 _) k ecell Aabs A locP locP).val
     let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP) ≫ desc
     letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
       (specULiftZIsTerminal.from P) locP).exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P.Opens) (x : Γ(P, U)),
       model.hom.app (op U) (ULift.up (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x))))
    (htP' :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP hS a
     let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S
       hP hP hZ.isAlgebraicStack hS f_abs p' (𝟙 _) k' ecell' Aabs A locP' locP').val
     let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP hZ f_abs Aabs locP'
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP') ≫ desc
     letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
       (specULiftZIsTerminal.from P') locP').exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P'.Opens) (x : Γ(P', U)),
       model'.hom.app (op U) (ULift.up (tP'.app U ((P'.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P'.universalDerivation (ULift.{u} ℤ)).d x))))
    :
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
    let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S hP hP' hS hS p p'
      (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm)
      A A' locP locP').val
    ∀ (U : P.Opens) (x : Γ(P, U)),
      (((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
          (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP)
          (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP')
          Ω Ω' model model').choose_spec.choose_spec μ).exists.choose).app
        ((Opens.map q.base).obj U)
          (q.pullbackSections Ω U (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
        tP'.app (q ⁻¹ᵁ U) ((P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x)) := by
  refine fun U x => ?_
  obtain ⟨c, φ, hφ, hsq, hc⟩ := absoluteCotangentSquareValue hS p p' q overS a k k' ecell ecell'
  exact IsFlatDegreeZeroMap.natural q inferInstance _ _ _ _ _ _ _ _ model _ model' _ _ _ _ φ ⟨rfl⟩ hφ _ _ hsq U
    _ _ _ _ (htP U x) (hc U x) (htP' (q ⁻¹ᵁ U) (q.app U x))

end HodgeAtoms.Stack
