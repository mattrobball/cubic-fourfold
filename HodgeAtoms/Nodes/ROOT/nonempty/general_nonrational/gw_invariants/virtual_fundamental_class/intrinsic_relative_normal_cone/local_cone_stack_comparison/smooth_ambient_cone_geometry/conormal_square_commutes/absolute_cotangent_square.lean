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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.terminal_descent_square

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
/-- The absolute cotangent maps of two charts and the maps to the relative cotangent objects
form a commutative square of derived maps. -/
theorem absoluteCotangentSquare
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
    ∃ δ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hZ hP).comp (inducedEtaleRingedToposMorphism g hP hP'))
        ((inducedEtaleRingedToposMorphism idZ hZ hZ).comp
          (inducedEtaleRingedToposMorphism f' hZ hP')),
      (dmStackDerivedPullback g hP hP').map μet ≫ μ =
        (show (dmStackDerivedPullback g hP hP').obj K0 ⟶ L0 from
          ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hZ hP)
            (inducedEtaleRingedToposMorphism f' hZ hP') (inducedEtaleRingedToposMorphism idZ hZ hZ)
            (inducedEtaleRingedToposMorphism g hP hP') δ) ≫ μet' := by
  intro hP hP' A A' μ Z f f' g idZ idP idP' idS hZ hZa Aabs Aabs' presP presP' descP descP' Labs Labs' μet μet' K0 L0
  obtain ⟨e0⟩ := terminalMapsIso (g ≫ f) (f' ≫ idZ)
  obtain ⟨β0⟩ := terminalMapsIso (idS ≫ k) (k' ≫ idZ)
  obtain ⟨e1⟩ := terminalMapsIso (g ≫ f) (p' ≫ (idS ≫ k))
  exact ⟨_, descentSquare (X := schemeStack P) (X' := schemeStack P') (Z := schemeStack Z)
    hP hP' hS hZ g (fun x y => terminalIsoSubsingleton x y) ecell ecell'
    (overS ≪≫ (Bicategory.rightUnitor p').symm) e0 β0 e1 Aabs Aabs' A A'⟩

end HodgeAtoms.Stack
