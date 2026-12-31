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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.flat_map_derivation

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

private theorem functorMap_id_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {K : C} {M : D} (c : F.obj K ⟶ M) : F.map (𝟙 K) ≫ c = c := by simp

set_option backward.isDefEq.respectTransparency false in
private theorem presheafMap_id_app {P : Scheme.{u}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))) (U : P.Opens)
    (z : (schemeEtaleZariskiModulePresheaf P ((H₀).obj K)).obj (op U)) :
    z = (schemeEtaleZariskiModulePresheafMap ((H₀).map (𝟙 K))).choose.app (op U) z := by
  rw [(schemeEtaleZariskiModulePresheafMap _).choose_spec]
  simp only [CategoryTheory.Functor.map_id]
  rfl

theorem absoluteFlatValueOver
    {R₁ R₂ : CommRingCat.{u}} {P Q : Scheme.{u}}
    (f₁ : P ⟶ Spec R₁) (s : Q ⟶ Spec R₂) (r : Q ⟶ P) [Flat r]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    (ηZ : Sheaf.RingedToposMorphism (SmallRing (Spec R₁)) (SmallRing (Spec R₂)))
    (δ : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap f₁)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁)))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))
      (ηZ.comp
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₂)))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))))
    (t₁ : P ⟶ Spec R₁) (ht₁ : f₁ ≫ (Iso.refl (Spec R₁)).hom = t₁)
    (a : letI : P.Over (Spec R₁) := ⟨t₁⟩
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj (P.relativeDifferentials R₁).val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj
          (@dmEtaleCotangentComplex (schemeStack P) (schemeStack (Spec R₁)) (schemeStackMap f₁)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁))) locP)))
    (ha : HEq a (@ordinarySchemeDegreeZeroModel R₁ P (Spec R₁) (Iso.refl _) f₁
      locP).exists.choose)
    (t : Q ⟶ Spec R₂) (ht : s ≫ (Iso.refl (Spec R₂)).hom = t)
    (b : letI : Q.Over (Spec R₂) := ⟨t⟩
      uliftModulePresheaf.{u + 1} Q.ringCatSheaf.obj (Q.relativeDifferentials R₂).val ≅
        schemeEtaleZariskiModulePresheaf Q ((H₀).obj
          (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack (Spec R₂)) (schemeStackMap s)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₂))) locQ)))
    (hb : HEq b (@ordinarySchemeDegreeZeroModel R₂ Q (Spec R₂) (Iso.refl _) s
      locQ).exists.choose) :
    letI : P.Over (Spec R₁) := ⟨t₁⟩
    letI : Q.Over (Spec R₂) := ⟨t⟩
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hZ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁))
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₂))
    let K0 := @dmEtaleCotangentComplex (schemeStack P) (schemeStack (Spec R₁)) (schemeStackMap f₁) hP hZ locP
    let L0 := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack (Spec R₂)) (schemeStackMap s) hQ hV locQ
    let c : (dmStackDerivedPullback (schemeStackMap r) hP hQ).obj K0 ⟶ L0 :=
      ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP)
        (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ) ηZ
        (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ) δ
    ∀ φ : (Scheme.Modules.pullback r).obj (P.relativeDifferentials R₁) ⟶ Q.relativeDifferentials R₂,
      IsFlatDegreeZeroMap r inferInstance K0 L0 (P.relativeDifferentials R₁)
        (Q.relativeDifferentials R₂) a b c φ →
      ∀ (U : P.Opens) (x : Γ(P, U)),
        φ.app ((Opens.map r.base).obj U) (r.pullbackSections (P.relativeDifferentials R₁) U
          ((P.universalDerivation R₁).d x)) = (Q.universalDerivation R₂).d (r.app U x) := by
  subst ht₁ ht
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  refine fun φ h U x => ?_
  have hv := IsFlatDegreeZeroMap.app_derivation (Iso.refl (Spec R₁)) (Iso.refl (Spec R₂))
    f₁ s r _ (ηZ := ηZ) (δ := δ) _ _ _ _ φ h (𝟙 _) (functorMap_id_comp _ _) U x
  exact hv _ (presheafMap_id_app _ U _)

end HodgeAtoms.Stack
