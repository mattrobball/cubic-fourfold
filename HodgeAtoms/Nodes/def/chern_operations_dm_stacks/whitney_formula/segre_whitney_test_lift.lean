module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjNativeComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section TestModuleFunctoriality

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

private def liftPreimage (T : Scheme.{u}) {A B : T.Modules}
    (f : (nativeZariskiModuleLift T).obj A ⟶ (nativeZariskiModuleLift T).obj B) :
    A ⟶ B :=
  letI : (nativeZariskiModuleLift T).Full := (nativeZariskiModuleLift_full_and_faithful T).1
  (nativeZariskiModuleLift T).preimage f

private theorem liftPreimage_map (T : Scheme.{u}) {A B : T.Modules}
    (f : (nativeZariskiModuleLift T).obj A ⟶ (nativeZariskiModuleLift T).obj B) :
    (nativeZariskiModuleLift T).map (liftPreimage T f) = f := by
  have : (nativeZariskiModuleLift T).Full := (nativeZariskiModuleLift_full_and_faithful T).1
  exact CategoryTheory.Functor.map_preimage (nativeZariskiModuleLift T) f

/-- Functoriality of `projectiveBundleTestEtalePullback` in a morphism of small étale modules. -/
def etaleMap_testEtaleMap
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (φ : F ⟶ G) {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    projectiveBundleTestEtalePullback hY F x ⟶ projectiveBundleTestEtalePullback hY G x :=
  (projectiveBundleTestEtalePullbackIso hY F x).hom ≫
    (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T))).map
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).map φ) ≫
    (projectiveBundleTestEtalePullbackIso hY G x).inv

/-- Unfolding equation for `etaleMap_testEtaleMap`. -/
theorem etaleMap_testEtaleMap_def
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (φ : F ⟶ G) {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    etaleMap_testEtaleMap hY φ x =
      (projectiveBundleTestEtalePullbackIso hY F x).hom ≫
        (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).map φ) ≫
        (projectiveBundleTestEtalePullbackIso hY G x).inv := by
  simp only [etaleMap_testEtaleMap]

theorem etaleMap_testEtaleMap_id
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    etaleMap_testEtaleMap hY (𝟙 F) x = 𝟙 _ := by
  simp [etaleMap_testEtaleMap]

theorem etaleMap_testEtaleMap_comp
    {F G H : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (φ : F ⟶ G) (ψ : G ⟶ H)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    etaleMap_testEtaleMap hY (φ ≫ ψ) x =
      etaleMap_testEtaleMap hY φ x ≫ etaleMap_testEtaleMap hY ψ x := by
  simp [etaleMap_testEtaleMap, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Naturality of `projectiveBundleEtaleBaseChange` in a morphism of small étale modules. -/
private theorem etaleMap_testEtaleMap_baseChange
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (φ : F ⟶ G) {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (projectiveBundleEtaleBaseChange hY F a).inv ≫
        etaleMap_testEtaleMap hY φ (projectiveBundlePoint x') =
      (Sheaf.modulePullback (structureSheafCommRing (schemeStack x.base).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack x'.base).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base))).map
          (etaleMap_testEtaleMap hY φ (projectiveBundlePoint x)) ≫
        (projectiveBundleEtaleBaseChange hY G a).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [projectiveBundleEtaleBaseChange_def, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, etaleMap_testEtaleMap, Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp]
  simp only [Iso.inv_hom_id_assoc]
  have hnat := (Sheaf.modulePullbackTwoIso.{u + 1}
      ((etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford x'.base)
          (projectiveBundlePointIso a)).trans
        (etaleRingedToposCompositionIso (projectiveBundlePoint x)
          (schemeStackMap a.base) hY (schemeStack_isDeligneMumford x.base)
          (schemeStack_isDeligneMumford x'.base))) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1}
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hY
          (schemeStack_isDeligneMumford x.base))
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base)
          (schemeStack_isDeligneMumford x'.base))).hom.naturality
    ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).map φ)
  dsimp only [Functor.comp_map] at hnat
  rw [CategoryTheory.Functor.map_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- Existence of the native projective-bundle test-module morphism induced by a small étale
morphism between modules of constant ranks. -/
theorem etaleMap_testModuleMap_exists
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {rF rG : ℕ} (hF : EtaleModuleHasRank F rF) (hG : EtaleModuleHasRank G rG)
    (φ : F ⟶ G) {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    ∃ m : (projectiveBundleTestModule hY F hF x).obj ⟶
        (projectiveBundleTestModule hY G hG x).obj,
      (nativeZariskiModuleLift T).map m =
        (projectiveBundleTestModule_liftIso hY F hF x).hom ≫
          (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map
            (etaleMap_testEtaleMap hY φ x) ≫
          (projectiveBundleTestModule_liftIso hY G hG x).inv :=
  ⟨liftPreimage T _, liftPreimage_map T _⟩

theorem etaleMap_testModuleMap_id
    {F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {rF : ℕ} (hF : EtaleModuleHasRank F rF)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    (etaleMap_testModuleMap_exists hY hF hF (𝟙 F) x).choose = 𝟙 _ := by
  have : (nativeZariskiModuleLift T).Faithful := (nativeZariskiModuleLift_full_and_faithful T).2
  apply (nativeZariskiModuleLift T).map_injective
  rw [(etaleMap_testModuleMap_exists hY hF hF (𝟙 F) x).choose_spec, etaleMap_testEtaleMap_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]

theorem etaleMap_testModuleMap_comp
    {F G H : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {rF rG rH : ℕ} (hF : EtaleModuleHasRank F rF) (hG : EtaleModuleHasRank G rG)
    (hH : EtaleModuleHasRank H rH) (φ : F ⟶ G) (ψ : G ⟶ H)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    (etaleMap_testModuleMap_exists hY hF hH (φ ≫ ψ) x).choose =
      (etaleMap_testModuleMap_exists hY hF hG φ x).choose ≫
        (etaleMap_testModuleMap_exists hY hG hH ψ x).choose := by
  have : (nativeZariskiModuleLift T).Faithful := (nativeZariskiModuleLift_full_and_faithful T).2
  apply (nativeZariskiModuleLift T).map_injective
  rw [CategoryTheory.Functor.map_comp,
    (etaleMap_testModuleMap_exists hY hF hH (φ ≫ ψ) x).choose_spec,
    (etaleMap_testModuleMap_exists hY hF hG φ x).choose_spec,
    (etaleMap_testModuleMap_exists hY hG hH ψ x).choose_spec,
    etaleMap_testEtaleMap_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The lifted test-module morphism intertwines the native projective-bundle pullback comparisons. -/
theorem etaleMap_testModuleMap_nat
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {rF rG : ℕ} (hF : EtaleModuleHasRank F rF) (hG : EtaleModuleHasRank G rG)
    (φ : F ⟶ G) {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x) :
    (projectiveBundleNativeComparison hY F hF a).hom ≫
        (etaleMap_testModuleMap_exists hY hF hG φ (projectiveBundlePoint x')).choose =
      (Scheme.Modules.pullback a.base).map
          ((etaleMap_testModuleMap_exists hY hF hG φ (projectiveBundlePoint x)).choose) ≫
        (projectiveBundleNativeComparison hY G hG a).hom := by
  have : (nativeZariskiModuleLift x'.base).Faithful :=
    (nativeZariskiModuleLift_full_and_faithful x'.base).2
  apply (nativeZariskiModuleLift x'.base).map_injective
  let sq := (schemeEtaleZariskiRingedSquare a.base).choose
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    projectiveBundleNativeComparison_map hY F hF a sq,
    projectiveBundleNativeComparison_map hY G hG a sq,
    projectiveBundleLiftedComparison_eq hY F hF a sq,
    projectiveBundleLiftedComparison_eq hY G hG a sq,
    (etaleMap_testModuleMap_exists hY hF hG φ (projectiveBundlePoint x')).choose_spec]
  have h1 := (asIso (nativeZariskiLift_pullback a.base)).inv.naturality
    ((etaleMap_testModuleMap_exists hY hF hG φ (projectiveBundlePoint x)).choose)
  dsimp only [Functor.comp_map] at h1
  rw [← Category.assoc ((nativeZariskiModuleLift x'.base).map _), h1, Category.assoc,
    (etaleMap_testModuleMap_exists hY hF hG φ (projectiveBundlePoint x)).choose_spec]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  congr 1
  have h2 := (projectiveBundleZariskiBaseChange a.base sq).naturality
    (etaleMap_testEtaleMap hY φ (projectiveBundlePoint x))
  dsimp only [Functor.comp_map] at h2
  conv_rhs =>
    arg 2
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  conv_rhs =>
    rw [← Category.assoc, h2, Category.assoc]
  congr 1
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, etaleMap_testEtaleMap_baseChange hY φ a]

/-- An isomorphism of small étale modules of constant rank induces compatible pointwise
isomorphisms of native projective-bundle test modules intertwining `stackProjNativeComparison`. -/
theorem etaleIso_testModuleIso_exists
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    {r : ℕ} (hF : EtaleModuleHasRank F r) (hG : EtaleModuleHasRank G r)
    (e : F ≅ G) :
    ∃ i : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y),
        projectiveBundleTestModule hY F hF x ≅ projectiveBundleTestModule hY G hG x,
      ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        stackProjNativeComparison Y hY F hF a ≪≫ i (projectiveBundlePoint x') =
          (FiniteLocallyFreeSheaf.pullback a.base).mapIso (i (projectiveBundlePoint x)) ≪≫
            stackProjNativeComparison Y hY G hG a := by
  refine ⟨fun {T} x => ObjectProperty.isoMk _
    { hom := (etaleMap_testModuleMap_exists hY hF hG e.hom x).choose
      inv := (etaleMap_testModuleMap_exists hY hG hF e.inv x).choose
      hom_inv_id := by
        rw [← etaleMap_testModuleMap_comp, e.hom_inv_id, etaleMap_testModuleMap_id]
      inv_hom_id := by
        rw [← etaleMap_testModuleMap_comp, e.inv_hom_id, etaleMap_testModuleMap_id] },
    fun {x' x} a => ?_⟩
  apply Iso.ext
  apply ObjectProperty.hom_ext
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.isoMk,
    ObjectProperty.FullSubcategory.comp_hom]
  rw [stackProjNativeComparison_hom_hom, stackProjNativeComparison_hom_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) (etaleMap_testModuleMap_nat hY hF hG e.hom a)

end TestModuleFunctoriality

end HodgeAtoms.Stack
