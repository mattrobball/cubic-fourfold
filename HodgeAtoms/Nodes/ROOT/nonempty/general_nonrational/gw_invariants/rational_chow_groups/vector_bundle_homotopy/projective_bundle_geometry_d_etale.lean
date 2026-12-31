module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Action of `stackFiniteLocallyFree_toEtaleMap δ` on a compatible section realized via
`stackFiniteLocallyFree_toEtaleSection`. -/
private theorem stackFiniteLocallyFree_toEtaleMap_app_toEtaleSection {Y : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Y} (δ : M₀.carrier ⟶ M₁.carrier)
    (U : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M₀.carrier U.unop)) :
    ((stackFiniteLocallyFree_toEtaleMap δ).val.app U).hom
      (stackFiniteLocallyFree_toEtaleSection M₀ U s) =
    stackFiniteLocallyFree_toEtaleSection M₁ U
      ⟨fun j => (δ.val.app (op (etaleElemToCoGroth U.unop j))).hom (s.1 j), fun {_ _} h => by
        have hnat := congrArg (fun f => f.hom (s.1 _))
          (δ.val.naturality (etaleElemHomToCoGroth U.unop h).op)
        exact hnat.symm.trans (congrArg (fun x => (δ.val.app _).hom x) (s.2 h))⟩ :=
  stackFiniteLocallyFree_toEtaleMap_section δ U s _ (fun _ => rfl)

section EtalePullbackNaturality

/-- Abstract categorical helper: if `f ≫ d₁ = d₀ ≫ g` with `d₀, d₁` isomorphisms in a category
with zero morphisms, then `f = 0 ↔ g = 0`. -/
private theorem eq_zero_iff_of_iso_square {𝒞 : Type*} [Category 𝒞] [HasZeroMorphisms 𝒞]
    {A B A' B' : 𝒞} {f : A ⟶ B} {g : A' ⟶ B'} {d₀ : A ⟶ A'} {d₁ : B ⟶ B'}
    [IsIso d₀] [IsIso d₁] (h : f ≫ d₁ = d₀ ≫ g) : f = 0 ↔ g = 0 := by
  constructor
  · intro hf
    apply (cancel_epi d₀).mp
    rw [← h, hf, Limits.zero_comp, Limits.comp_zero]
  · intro hg
    apply (cancel_mono d₁).mp
    rw [h, hg, Limits.comp_zero, Limits.zero_comp]

private theorem presheafOfModules_restrictScalars_id_map_app_apply {C : Type*} [Category C]
    {R : Cᵒᵖ ⥤ RingCat.{v}} {M₁ M₂ : PresheafOfModules.{v} R}
    (f : M₁ ⟶ M₂) (U : Cᵒᵖ) (x : M₁.obj U) :
    (((PresheafOfModules.restrictScalars (𝟙 R)).map f).app U).hom x = (f.app U).hom x := rfl

private theorem sheaf_comp_toType_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    {A : Sheaf J (Type (u + 1))} {M N : SheafOfModules.{u + 1} R}
    (m : A ⟶ (SheafOfModules.toSheaf R ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M)
    (f : M ⟶ N) (W : C) (p : A.obj.obj (op W)) :
    (m ≫ (SheafOfModules.toSheaf R ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})).map f).hom.app (op W) p =
      (f.val.app (op W)).hom (m.hom.app (op W) p) := rfl

private theorem adj_eq_zero_iff_right_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [HasZeroMorphisms 𝒞] [HasZeroMorphisms 𝒟]
    {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)
    [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    {A B : 𝒟} (f : A ⟶ B) [IsIso (adj.counit.app A)] [IsIso (adj.counit.app B)] :
    f = 0 ↔ R.map f = 0 := by
  constructor
  · intro hf; rw [hf, R.map_zero]
  · intro hf
    have hnat := adj.counit.naturality f
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hf, L.map_zero, Limits.zero_comp] at hnat
    exact (cancel_epi (adj.counit.app A)).mp (hnat.symm.trans (Limits.comp_zero).symm)

private theorem eq_zero_iff_of_faithful_iso_square {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    [HasZeroMorphisms 𝒞] [HasZeroMorphisms 𝒟]
    (N : 𝒞 ⥤ 𝒟) [N.Faithful] [N.PreservesZeroMorphisms]
    {A B : 𝒟} {X Y : 𝒞} (f : A ⟶ B) (g : X ⟶ Y) (d₀ : A ⟶ N.obj X) (d₁ : B ⟶ N.obj Y)
    [IsIso d₀] [IsIso d₁] (h : f ≫ d₁ = d₀ ≫ N.map g) : f = 0 ↔ g = 0 :=
  (eq_zero_iff_of_iso_square h).trans
    ⟨fun h1 => N.map_injective (h1.trans (N.map_zero _ _).symm),
      fun hg => by rw [hg, N.map_zero]⟩

/-- Extensionality for sections of the direct image along `inducedEtaleRingedToposMorphism g`:
for sheaves of modules `A` and `B` on the etale site of `X'` and `c : A ⟶ B`, a section `lhs` of
the direct image of `B` over an etale object `V` on `X` equals the direct image of `c` applied to
a section `t` of the direct image of `A` over `V`, provided that for every etale object `W` on
`X'` and every section `p` of the section-pair functor at `V`, `W`, the value of `lhs` at `p`
equals `c` at `W` applied to the value of `t` at `p`. -/
private theorem inducedEtaleDirectImage_section_eq
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (lhs : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj B).val.obj (op V))
    (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj (op V))
    (h : ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)),
      (show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from lhs).hom.app (op W) p =
      (c.val.app (op W)).hom
        ((show (sectionPairFunctor g hX hX').obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from t).hom.app (op W) p)) :
    lhs = (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app (op V)).hom t := by
  have hDir := inducedEtaleDirectImage_map_apply g hX hX' c V t
  refine Eq.trans ?_ hDir.symm
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  cases W with | op W =>
  ext p
  exact (h W p).trans (sheaf_comp_toType_apply _ c W p).symm

private theorem adj_square_of_transpose {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)
    {A₀ A₁ : 𝒞} {B₀ B₁ : 𝒟} (f : A₀ ⟶ A₁) (g : B₀ ⟶ B₁)
    (c₀ : L.obj A₀ ⟶ B₀) (c₁ : L.obj A₁ ⟶ B₁)
    (h : f ≫ adj.homEquiv A₁ B₁ c₁ = adj.homEquiv A₀ B₀ c₀ ≫ R.map g) :
    L.map f ≫ c₁ = c₀ ≫ g := by
  apply (adj.homEquiv A₀ B₁).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, h]

private theorem sheafOfModules_hom_ext_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
    {M N : SheafOfModules.{v} R} {f g : M ⟶ N}
    (h : ∀ (U : C) (x : M.val.obj (op U)), (f.val.app (op U)).hom x = (g.val.app (op U)).hom x) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  ext x
  exact h U x

private theorem restrictScalars_map_val_app_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R S : Sheaf J RingCat.{v}} (f : R ⟶ S)
    {M N : SheafOfModules.{v} S} (φ : M ⟶ N) (U : Cᵒᵖ) (x : M.val.obj U) :
    (((SheafOfModules.restrictScalars f).map φ).val.app U).hom x = (φ.val.app U).hom x := rfl

/-- `stackFiniteLocallyFree_liftPullbackToEtaleDirectImage` is natural in `φ : M₀.carrier ⟶ M₁.carrier`. -/
private theorem stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_naturality {S : Scheme.{u}}
    (Y : StackOver S) {M₀ M₁ : StackFiniteLocallyFreeModule Y.X}
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
        (stackFiniteLocallyFree_pullbackHom φ x).hom ≫
      stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₁ x =
    stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₀ x ≫
      eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x) ≫
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
          (SheafOfModules.restrictScalars
            (structureSheafComparison (schemeStack x.base)).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) ≫
      eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm := by
  let R_ZT := TauCeti.SheafOfModules.ringCatSheaf
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
  apply ((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R_ZT.obj)).homEquiv _ _).injective
  have hpre : ∀ (M : StackFiniteLocallyFreeModule Y.X),
      (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R_ZT.obj)).homEquiv _ _
        (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x) =
      stackFiniteLocallyFree_liftPullbackToEtalePreMap Y M x := fun M => by
    rw [stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_def, nativeZariskiModuleLiftDesc_def]
    exact Equiv.apply_symm_apply _ _
  have hL1 : (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R_ZT.obj)).homEquiv _ _
      ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
        (stackFiniteLocallyFree_pullbackHom φ x).hom ≫
        stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₁ x) =
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map
        (stackFiniteLocallyFree_pullbackHom φ x).hom ≫
        stackFiniteLocallyFree_liftPullbackToEtalePreMap Y M₁ x := by
    rw [← hpre M₁]
    exact (PresheafOfModules.sheafificationAdjunction.{u + 1}
      (𝟙 R_ZT.obj)).homEquiv_naturality_left _ _
  have hR1 : (PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R_ZT.obj)).homEquiv _ _
      (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₀ x ≫
        (eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x) ≫
        (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
          (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
            (SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack x.base)).hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
            eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm)) =
      stackFiniteLocallyFree_liftPullbackToEtalePreMap Y M₀ x ≫
        (PresheafOfModules.restrictScalars (𝟙 R_ZT.obj)).map
          (eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x) ≫
          (Sheaf.moduleDirectImage
            (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
            (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
              (SheafOfModules.restrictScalars
                (structureSheafComparison (schemeStack x.base)).hom).map
                (stackFiniteLocallyFree_toEtaleMap
                  (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
              eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm).val := by
    rw [← hpre M₀]
    exact (PresheafOfModules.sheafificationAdjunction.{u + 1}
      (𝟙 R_ZT.obj)).homEquiv_naturality_right _ _
  refine hL1.trans (Eq.trans ?_ hR1.symm)
  apply PresheafOfModules.hom_ext
  intro Uop
  apply ModuleCat.hom_ext
  ext s
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    ModuleCat.comp_apply]
  change ((stackFiniteLocallyFree_liftPullbackToEtalePreMap Y M₁ x).app Uop).hom
      ((((HodgeAtoms.SchemeEtaleZariski.nativeZariskiPresheafLift x.base).map
        (stackFiniteLocallyFree_pullbackHom φ x).hom).app Uop).hom s) =
    ((eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x) ≫
        (Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
          (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
            (SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack x.base)).hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
            eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm).val.app Uop).hom
      (((stackFiniteLocallyFree_liftPullbackToEtalePreMap Y M₀ x).app Uop).hom s)
  rw [stackFiniteLocallyFree_liftPullbackToEtalePreMap_app,
    stackFiniteLocallyFree_liftPullbackToEtalePreMap_app,
    stackFiniteLocallyFree_liftPullbackToEtaleAppFun_def,
    stackFiniteLocallyFree_liftPullbackToEtaleAppFun_def]
  let V : x.base.Opens := AsSmall.equiv.inverse.obj Uop.unop
  let chart := ((schemeEtaleComparisonFunctor x.base).obj (Scheme.Etale.mk (𝟙 x.base))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack x.base).toSchPseudofunctor x.base
    chart.v chart.isEtale
  have hCast := stackFiniteLocallyFree_pullbackEtaleDirectImage_map_cast Y x
    ((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack x.base)).hom).map
      (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ))) Uop
    (stackFiniteLocallyFree_toEtaleSection
      (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M₀) (op (G.obj V))
      ⟨fun j =>
        let h_j : j.1.unop ⟶ x.base := pt (yoneda.obj x.base) (etaleElemToCoGroth (G.obj V) j).fiber
        let a_j := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
        ((M₀.pullbackIso x).inv.app (op (Over.mk a_j))
          (h_j.pullbackSectionsLE (M₀.pullback x).obj V ⊤
            (zariskiRestriction_elem_preimage_top x.base V j) s.down)),
        fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y M₀ x Uop s a⟩)
  refine Eq.trans ?_ hCast.symm
  apply congrArg (cast (etaleZariskiDirectImage_obj_eq Y M₁ x Uop).symm)
  have hmap := stackFiniteLocallyFree_toEtaleMap_app_toEtaleSection
    (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ) (op (G.obj V))
    ⟨fun j =>
      let h_j : j.1.unop ⟶ x.base := pt (yoneda.obj x.base) (etaleElemToCoGroth (G.obj V) j).fiber
      let a_j := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h_j
      ((M₀.pullbackIso x).inv.app (op (Over.mk a_j))
        (h_j.pullbackSectionsLE (M₀.pullback x).obj V ⊤
          (zariskiRestriction_elem_preimage_top x.base V j) s.down)),
      fun {_ _} a => stackFiniteLocallyFree_liftPullbackToEtaleSection_compat Y M₀ x Uop s a⟩
  refine Eq.trans ?_ hmap.symm
  apply congrArg (stackFiniteLocallyFree_toEtaleSection
    (stackFiniteLocallyFree_pullback (projectiveBundlePoint x) M₁) (op (G.obj V)))
  apply Subtype.ext
  funext j
  let h := pt (yoneda.obj x.base) (etaleElemToCoGroth (G.obj V) j).fiber
  let a := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber h
  have hnatPSL := Scheme.Hom.pullbackSectionsLE_naturality h (M₀.pullback x).obj V ⊤
    (zariskiRestriction_elem_preimage_top x.base V j)
    (stackFiniteLocallyFree_pullbackHom φ x).hom s.down
  have harr := stackFiniteLocallyFree_pullbackHom_arrowApp φ a
    (h.pullbackSectionsLE (M₀.pullback x).obj V ⊤
      (zariskiRestriction_elem_preimage_top x.base V j) s.down)
  have hval : (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ).val.app
      (op (etaleElemToCoGroth (G.obj V) j)) =
      φ.val.app (op ((Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
        (etaleElemToCoGroth (G.obj V) j))) :=
    congrArg (fun η => η.app (op (etaleElemToCoGroth (G.obj V) j)))
      (stackFiniteLocallyFree_pullbackMap_val (projectiveBundlePoint x) φ)
  have hstep : ((M₁.pullbackIso x).inv.app (op (Over.mk a))).hom
      (h.pullbackSectionsLE (M₁.pullback x).obj V ⊤
        (zariskiRestriction_elem_preimage_top x.base V j)
        (((stackFiniteLocallyFree_pullbackHom φ x).hom.val.app (op V)).hom s.down)) =
      (φ.val.app (op ((Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
        (etaleElemToCoGroth (G.obj V) j)))).hom
        (((M₀.pullbackIso x).inv.app (op (Over.mk a))).hom
          (h.pullbackSectionsLE (M₀.pullback x).obj V ⊤
            (zariskiRestriction_elem_preimage_top x.base V j) s.down)) := by
    have h1 := congrArg (((M₁.pullbackIso x).inv.app (op (Over.mk a))).hom) hnatPSL.symm
    have h2 := congrArg (((M₁.pullbackIso x).inv.app (op (Over.mk a))).hom) harr
    refine h1.trans (h2.trans ?_)
    let w := (φ.val.app (op ((Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
        (etaleElemToCoGroth (G.obj V) j)))).hom
      (((M₀.pullbackIso x).inv.app (op (Over.mk a))).hom
        (h.pullbackSectionsLE (M₀.pullback x).obj V ⊤
          (zariskiRestriction_elem_preimage_top x.base V j) s.down))
    change ((M₁.pullbackIso x).inv.app (op (Over.mk a))).hom
      (((M₁.pullbackIso x).hom.app (op (Over.mk a))).hom w) = w
    exact congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk a))).hom w) (M₁.pullbackIso x).hom_inv_id
  exact hstep.trans (congrArg
    (fun η : (M₀.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
        (etaleElemToCoGroth (G.obj V) j)))) ⟶
      (M₁.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map (projectiveBundlePoint x)).obj
        (etaleElemToCoGroth (G.obj V) j)))) =>
      η.hom (((M₀.pullbackIso x).inv.app (op (Over.mk a))).hom
        (h.pullbackSectionsLE (M₀.pullback x).obj V ⊤
          (zariskiRestriction_elem_preimage_top x.base V j) s.down)))
    hval.symm)

private theorem nat_square_of_factor_inv {𝒞 : Type*} [Category 𝒞]
    {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : 𝒞}
    (f : A₀ ⟶ A₁) (m : B₀ ⟶ B₁) (g : D₀ ⟶ D₁)
    (p₀ : A₀ ⟶ B₀) (p₁ : A₁ ⟶ B₁)
    (e₀ : B₀ ⟶ C₀) (e₁ : B₁ ⟶ C₁) (e₀' : C₀ ⟶ B₀)
    (k₀ : D₀ ⟶ C₀) (k₁ : D₁ ⟶ C₁) [IsIso k₀] [IsIso k₁]
    (he₀ : e₀ ≫ e₀' = 𝟙 B₀)
    (h1 : f ≫ p₁ = p₀ ≫ m)
    (h2 : g ≫ k₁ = k₀ ≫ e₀' ≫ m ≫ e₁) :
    f ≫ (p₁ ≫ e₁ ≫ inv k₁) = (p₀ ≫ e₀ ≫ inv k₀) ≫ g := by
  have hstep : e₀ ≫ inv k₀ ≫ g = (m ≫ e₁) ≫ inv k₁ := by
    rw [IsIso.eq_comp_inv]
    simp only [Category.assoc, h2, IsIso.inv_hom_id_assoc]
    rw [← Category.assoc e₀ e₀', he₀, Category.id_comp]
  calc f ≫ (p₁ ≫ e₁ ≫ inv k₁)
      = (f ≫ p₁) ≫ e₁ ≫ inv k₁ := by simp only [Category.assoc]
    _ = (p₀ ≫ m) ≫ e₁ ≫ inv k₁ := by rw [h1]
    _ = p₀ ≫ ((m ≫ e₁) ≫ inv k₁) := by simp only [Category.assoc]
    _ = p₀ ≫ (e₀ ≫ inv k₀ ≫ g) := by rw [← hstep]
    _ = (p₀ ≫ e₀ ≫ inv k₀) ≫ g := by simp only [Category.assoc]

private theorem stackProjectiveBundle_etalePullbackToLiftPullback_inv_comp {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    letI := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y M x
    (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale M)
          (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base) M ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M x).symm) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M x).symm ≫
        inv (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M x) := by
  have := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y M x
  rw [stackProjectiveBundle_etalePullbackToLiftPullback_def Y hY M x, ← Category.assoc,
    ← (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map_comp,
    Iso.inv_hom_id_assoc]

private theorem stackProjectiveBundle_etalePullbackToLiftPullback_nat1 {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {M₀ M₁ : StackFiniteLocallyFreeModule Y.X}
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap φ))) ≫
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base) M₁ ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) =
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base) M₀ ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x).symm) ≫
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
          (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
          eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm) := by
  rw [← (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map_comp,
    ← (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map_comp]
  apply congrArg (Sheaf.moduleDirectImage
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
  rw [← Category.assoc,
    stackFiniteLocallyFree_etalePullbackComparison_naturality
      (projectiveBundlePoint x) hY (schemeStack_isDeligneMumford x.base) φ,
    Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- `stackProjectiveBundle_etalePullbackToLiftPullback` is natural in `φ : M₀.carrier ⟶ M₁.carrier`
(after transporting along `projectiveBundleTestEtalePullbackIso`). -/
theorem stackProjectiveBundle_etalePullbackToLiftPullback_naturality {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {M₀ M₁ : StackFiniteLocallyFreeModule Y.X}
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap φ))) ≫
      ((Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
        (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale M₁)
          (projectiveBundlePoint x)).inv ≫
        stackProjectiveBundle_etalePullbackToLiftPullback Y hY M₁ x) =
    ((Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      (projectiveBundleTestEtalePullbackIso hY (stackFiniteLocallyFree_toEtale M₀)
        (projectiveBundlePoint x)).inv ≫
      stackProjectiveBundle_etalePullbackToLiftPullback Y hY M₀ x) ≫
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
        (stackFiniteLocallyFree_pullbackHom φ x).hom := by
  have := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y M₀ x
  have := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_isIso Y M₁ x
  rw [stackProjectiveBundle_etalePullbackToLiftPullback_inv_comp Y hY M₀ x,
    stackProjectiveBundle_etalePullbackToLiftPullback_inv_comp Y hY M₁ x]
  let f := (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap φ)))
  let m := (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      (eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack x.base)).hom).map
          (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap (projectiveBundlePoint x) φ)) ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm)
  let g := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
      (stackFiniteLocallyFree_pullbackHom φ x).hom
  let p₀ := (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      (stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base) M₀ ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₀ x).symm)
  let p₁ := (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      (stackFiniteLocallyFree_etalePullbackComparison (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base) M₁ ≫
        eqToHom (stackFiniteLocallyFree_pullbackEtale_def Y M₁ x).symm)
  let e₀ := eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x).symm
  let e₁ := eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₁ x).symm
  let e₀' := eqToHom (stackFiniteLocallyFree_pullbackEtaleDirectImage_def Y M₀ x)
  let k₀ := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₀ x
  let k₁ := stackFiniteLocallyFree_liftPullbackToEtaleDirectImage Y M₁ x
  exact nat_square_of_factor_inv f m g p₀ p₁ e₀ e₁ e₀' k₀ k₁
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    (stackProjectiveBundle_etalePullbackToLiftPullback_nat1 Y hY φ x)
    (stackFiniteLocallyFree_liftPullbackToEtaleDirectImage_naturality Y φ x)

/-- For a constant-rank Cartesian module on a Deligne–Mumford stack,
`stackProjectiveBundle_etalePullbackToLiftPullback` is an isomorphism. -/
theorem stackProjectiveBundle_etalePullbackToLiftPullback_isIso_of_rank {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = r)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M x) := by
  obtain ⟨φ, hφ_lift, -⟩ := stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM
  have h := hφ_lift x
  have h1 : IsIso ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).map
      (φ x).hom.hom) :=
    inferInstanceAs (IsIso ((HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).mapIso
      ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso (φ x))).hom)
  rw [h] at h1
  exact IsIso.of_isIso_comp_left
    (projectiveBundleTestModule_liftIso hY (stackFiniteLocallyFree_toEtale M)
      (stackFiniteLocallyFree_toEtale_hasRank hY M r hM) (projectiveBundlePoint x)).hom _

/-- For constant-rank Cartesian modules `M₀, M₁` on a Deligne–Mumford stack `Y`, a carrier
morphism `φ : M₀.carrier ⟶ M₁.carrier` has zero étale pullback at a test point `x` if and only
if its extracted scheme-level morphism `stackFiniteLocallyFree_pullbackHom φ x` is zero. -/
theorem etalePullback_toEtaleMap_eq_zero_iff {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {M₀ M₁ : StackFiniteLocallyFreeModule Y.X} {r₀ r₁ : ℕ}
    (hM₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₀.pullback x).rank t = r₀)
    (hM₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M₁.pullback x).rank t = r₁)
    (φ : M₀.carrier ⟶ M₁.carrier) (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    (Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base))).map
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap φ)) = 0 ↔
    stackFiniteLocallyFree_pullbackHom φ x = 0 := by
  have : IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M₀ x) :=
    stackProjectiveBundle_etalePullbackToLiftPullback_isIso_of_rank Y hY M₀ hM₀ x
  have : IsIso (stackProjectiveBundle_etalePullbackToLiftPullback Y hY M₁ x) :=
    stackProjectiveBundle_etalePullbackToLiftPullback_isIso_of_rank Y hY M₁ hM₁ x
  have hnat := stackProjectiveBundle_etalePullbackToLiftPullback_naturality Y hY φ x
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).Faithful :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful x.base).2
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base).Additive :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact x.base).1
  have hD_zero : (Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).map
      ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap φ))) = 0 ↔
      stackFiniteLocallyFree_pullbackHom φ x = 0 := by
    refine (eq_zero_iff_of_faithful_iso_square
      (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift x.base) _ _ _ _ hnat).trans ?_
    exact ⟨fun h1 => by apply ObjectProperty.hom_ext; exact h1, fun h => congrArg (fun m => m.hom) h⟩
  have hQC : ∀ (M : StackFiniteLocallyFreeModule Y.X) {r : ℕ},
      (∀ (z : Y.X.toSchPseudofunctor.CoGrothendieck) (t : z.base), (M.pullback z).rank t = r) →
      SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor))
        ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base))).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale M))) := by
    intro M r hM
    have hEt : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) r :=
      stackFiniteLocallyFree_toEtale_hasRank hY M r hM
    have : HasPullbacks (AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks Y.X.toSchPseudofunctor
    obtain ⟨q, hfree, hrank⟩ := hEt.exists_frames
    have : q.IsLocallyFreeData := hfree
    have hfin : ∀ i, Finite (q.generators i).I := fun i =>
      Finite.of_equiv (Fin r) (hrank i).some.symm
    have : q.IsFiniteType := { isFiniteType := fun i => { finite := hfin i } }
    have hFLF : SheafOfModules.isFiniteLocallyFree (structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale M) :=
      ⟨q.isLocallyFree, q.isFinitePresentation⟩
    have hFLF_comm := restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison Y.X)
      (stackFiniteLocallyFree_toEtale M) hFLF
    have hPB := HodgeAtoms.Stack.etalePullback_isFiniteLocallyFree hY
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)) hFLF_comm x.base (projectiveBundlePoint x)
    have : ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale M))).IsLocallyFree := hPB.1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree
      ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale M)))
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).counit.app
        ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base))).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale M₀)))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC M₀ hM₀)
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).counit.app
        ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
            (schemeStack_isDeligneMumford x.base))).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
            (stackFiniteLocallyFree_toEtale M₁)))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData x.base).2.1 _ (hQC M₁ hM₁)
  have := (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).isLeftAdjoint
  have := (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).isRightAdjoint
  have : (Sheaf.modulePullback
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
    (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : (Sheaf.moduleDirectImage
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have hL_iff_D := adj_eq_zero_iff_right_map
    (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
      (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} x.base).1
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism x.base))
    ((Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
        (schemeStack_isDeligneMumford x.base))).map
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap φ)))
  exact hL_iff_D.trans hD_zero

end EtalePullbackNaturality

section FiniteLocallyFreeEtale

/-- Any constant-rank Cartesian finite locally free module on a Deligne–Mumford stack restricts
to a finite locally free module over `structureSheafCommRing`. -/
theorem etaleModuleHasRank_comm_isFiniteLocallyFree {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (M : StackFiniteLocallyFreeModule X) (r : ℕ)
    (hM : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = r) :
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M)) := by
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  have hEt : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) r :=
    stackFiniteLocallyFree_toEtale_hasRank hX M r hM
  obtain ⟨q, hfree, hrank⟩ := hEt.exists_frames
  have : q.IsLocallyFreeData := hfree
  have hfin : ∀ i, Finite (q.generators i).I := fun i =>
    Finite.of_equiv (Fin r) (hrank i).some.symm
  have : q.IsFiniteType := { isFiniteType := fun i => { finite := hfin i } }
  have hFLF : SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale M) :=
    ⟨q.isLocallyFree, q.isFinitePresentation⟩
  exact restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison X)
    (stackFiniteLocallyFree_toEtale M) hFLF

/-- The internal hom `ihom Ominus1_comm pL_comm` in `projectiveBundleGeometryD` is finite
locally free over `structureSheafCommRing P.X`. -/
theorem projectiveBundleGeometryD_homLine_isFiniteLocallyFree
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M N : StackFiniteLocallyFreeModule X) (rM rN : ℕ)
    (hM : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN) :
    let toComm := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((ihom (toComm.obj (stackFiniteLocallyFree_toEtale M))).obj
        (toComm.obj (stackFiniteLocallyFree_toEtale N))) := by
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  have : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  exact SheafOfModules.isFiniteLocallyFree_ihom
    (M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M))
    (N := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N))
    (etaleModuleHasRank_comm_isFiniteLocallyFree hX M rM hM)
    (etaleModuleHasRank_comm_isFiniteLocallyFree hX N rN hN)

end FiniteLocallyFreeEtale


end HodgeAtoms.Stack
