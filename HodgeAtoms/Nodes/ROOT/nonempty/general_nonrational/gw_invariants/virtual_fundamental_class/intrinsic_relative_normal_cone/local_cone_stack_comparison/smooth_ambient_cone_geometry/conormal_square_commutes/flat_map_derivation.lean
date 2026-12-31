module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat_refl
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

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

theorem IsFlatDegreeZeroMap.app_derivation
    {R₁ R₂ : CommRingCat.{u}} {P Q Z V : Scheme.{u}}
    (eZ : Z ≅ Spec R₁) (eV : V ≅ Spec R₂)
    (f₁ : P ⟶ Z) (s : Q ⟶ V) (r : Q ⟶ P) (hr : Flat r)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    {ηZ : Sheaf.RingedToposMorphism (SmallRing Z) (SmallRing V)}
    {δ : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap f₁)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))
      (ηZ.comp
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))}
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))))
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj K))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).obj K ⟶
      dmEtaleCotangentComplex (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
    (φ : letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
      (Scheme.Modules.pullback r).obj Ω ⟶ Q.relativeDifferentials R₂)
    (h : letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
      IsFlatDegreeZeroMap r hr K (dmEtaleCotangentComplex (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
        Ω (Q.relativeDifferentials R₂) model (ordinarySchemeDegreeZeroModel eV s).exists.choose μ φ)
    (μ' : dmEtaleCotangentComplex (schemeStackMap f₁)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)) ⟶ K)
    (hμ :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
      let hZ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      (dmStackDerivedPullback (schemeStackMap r) hP hQ).map μ' ≫ μ =
        ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP)
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ)
          ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ) δ)
    (U : P.Opens) (x : Γ(P, U)) (y : Ω.val.obj (op U)) :
    letI : P.Over (Spec R₁) := ⟨f₁ ≫ eZ.hom⟩
    letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
    let a := (ordinarySchemeDegreeZeroModel eZ f₁).exists.choose
    (model.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map μ')).choose.app (op U)
        (a.hom.app (op U) (ULift.up ((P.universalDerivation R₁).d x)))) →
    φ.app ((Opens.map r.base).obj U) (r.pullbackSections Ω U y) =
      (Q.universalDerivation R₂).d (r.app U x) := by
  rw [h.eq]
  exact @smoothChartAbsoluteDerivationCompat_flat R₁ R₂ P Q Z V eZ eV f₁ s r hr _ _ ηZ δ K Ω model
    μ' μ hμ U x y

end HodgeAtoms.Stack
