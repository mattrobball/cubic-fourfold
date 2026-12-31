module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.presheafOfModules_mkHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Two adjunction units followed by the image of a twice transposed map give the map back. -/
private theorem adjunction_two_units {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} (a₁ : L₁ ⊣ R₁) {L₂ : D ⥤ E} {R₂ : E ⥤ D} (a₂ : L₂ ⊣ R₂)
    (A : C) (B : E) (f : A ⟶ R₁.obj (R₂.obj B)) :
    (a₁.unit.app A ≫ R₁.map (a₂.unit.app (L₁.obj A))) ≫
      R₁.map (R₂.map ((a₂.homEquiv _ B).symm ((a₁.homEquiv A _).symm f))) = f := by
  rw [Category.assoc, ← R₁.map_comp, ← a₂.homEquiv_unit, Equiv.apply_symm_apply]
  exact (a₁.homEquiv_unit _ _ _).symm.trans ((a₁.homEquiv _ _).apply_symm_apply f)

/-- Restricting scalars along the inverse and then along the isomorphism returns the module. -/
theorem sheafOfModules_restrictScalarsCancel_isIso {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u + 1}} (e : R ≅ R')
    (M : SheafOfModules.{u + 1} R) : IsIso (sheafOfModules_restrictScalarsCancel e M) := by
  have h : IsIso ((SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1}).map
      (sheafOfModules_restrictScalarsCancel e M)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun V => ?_
    exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩
  exact isIso_of_reflects_iso _
    (SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1})

/-- The morphism induced out of the small étale sheaf restricts to the given presheaf map
on compatible sections. -/
theorem stackFiniteLocallyFree_toEtaleDesc_app_toEtaleSection
    {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    (N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (f : stackFiniteLocallyFree_etalePresheaf F.carrier ⟶
      (PresheafOfModules.pushforward (F := 𝟭 _)
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
        ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj N.val))
    (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop)) :
    ((stackFiniteLocallyFree_toEtaleDesc F N f).val.app V).hom
        (stackFiniteLocallyFree_toEtaleSection F V s) = (f.app V).hom s := by
  delta stackFiniteLocallyFree_toEtaleSection stackFiniteLocallyFree_toEtaleUnit
    stackFiniteLocallyFree_toEtaleDesc
  dsimp only
  exact congrArg (fun m => (m.app V).hom s)
    (adjunction_two_units
      (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _)
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)))
      (PresheafOfModules.sheafificationAdjunction (𝟙 (structureSheaf Y.toSchPseudofunctor).obj))
      _ _ f)

/-- The adjoint transpose of the étale pullback comparison. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_homEquiv
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    (Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).homEquiv _ _
      (stackFiniteLocallyFree_etalePullbackComparison g hX hX' F) =
    (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleDesc F _
          (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' F)) ≫
      sheafOfModules_restrictScalarsCancel (structureSheafComparison X) _ := by
  rw [stackFiniteLocallyFree_etalePullbackComparison.eq_def]
  exact Equiv.apply_symm_apply _ _

/-- Étale direct image of a module map is postcomposition on maps out of section pairs. -/
theorem inducedEtaleDirectImage_map_apply
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (c : A ⟶ B) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
      (op V)) :
    (show (sectionPairFunctor g hX hX').obj V ⟶ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map c).val.app
        (op V)).hom t) =
    (show (sectionPairFunctor g hX hX').obj V ⟶ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj A from t) ≫ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map c := by
  refine (Sheaf.moduleDirectImage_map_app (inducedEtaleRingedToposMorphism g hX hX') c
    (op V) t).trans ?_
  delta inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism f_u
  dsimp only
  exact rfl

/-- On sections, a map composed after the adjunction unit is its transpose. -/
private theorem adjunction_unit_app_apply {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {R : Sheaf J RingCat.{u + 1}}
    {S : Sheaf K RingCat.{u + 1}} {L : SheafOfModules.{u + 1} R ⥤ SheafOfModules.{u + 1} S}
    {G : SheafOfModules.{u + 1} S ⥤ SheafOfModules.{u + 1} R} (adj : L ⊣ G)
    (A : SheafOfModules.{u + 1} R) (B : SheafOfModules.{u + 1} S) (c : L.obj A ⟶ B)
    (V : Cᵒᵖ) (x : A.val.obj V) :
    ((G.map c).val.app V).hom (((adj.unit.app A).val.app V).hom x) =
      ((adj.homEquiv A B c).val.app V).hom x := by
  rw [adj.homEquiv_unit]
  rfl

/-- The transpose of a map out of the étale pullback is the adjunction unit followed by it. -/
private theorem inducedEtale_app_unit
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (B : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (c : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj A ⟶ B)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : A.val.obj (op V)) :
    (show (sectionPairFunctor g hX hX').obj V ⟶ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj B from
      (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).homEquiv A B c).val.app (op V)).hom x) =
    (show (sectionPairFunctor g hX hX').obj V ⟶ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj A) from
      (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).unit.app A).val.app (op V)).hom x) ≫
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map c := by
  have h := adjunction_unit_app_apply (Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing X'.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hX')) A B c (op V) x
  rw [← h]
  exact inducedEtaleDirectImage_map_apply g hX hX' c V _

/-- The transpose of the comparison sends a compatible section to its pulled-back section. -/
private theorem etalePullback_transpose_apply
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W))
    (x : ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale F)).val.obj (op V))
    (hx : x = stackFiniteLocallyFree_toEtaleSection F (op V) s) :
    let k : (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) :=
      (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).homEquiv _ _
        (stackFiniteLocallyFree_etalePullbackComparison g hX hX' F)).val.app (op V)).hom x
    k.hom.app (op W) p =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p) := by
  subst hx
  intro k
  have hk : k = (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) from
      ((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' F).app (op V)).hom s) := by
    refine (congrArg (fun m => (m.val.app (op V)).hom
      (stackFiniteLocallyFree_toEtaleSection F (op V) s))
        (stackFiniteLocallyFree_etalePullbackComparison_homEquiv g hX hX' F)).trans ?_
    exact stackFiniteLocallyFree_toEtaleDesc_app_toEtaleSection F _ _ (op V) s
  rw [hk]
  delta stackFiniteLocallyFree_etalePullbackPreMap
  have laws := stackFiniteLocallyFree_etalePullbackPreMap_laws g hX hX' F
  refine (congrArg (fun m : (sectionPairFunctor g hX hX').obj V ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) =>
        m.hom.app (op W) p)
    (presheafOfModules_mkHom_app_apply _ _
      (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F) laws.1 laws.2.1 laws.2.2
      (op V) s)).trans ?_
  delta stackFiniteLocallyFree_etalePullbackAppFun
  exact rfl

/-- Every pulled-back compatible section is a value of the étale pullback comparison. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_exists_preimage
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    ∃ b : ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale F))).val.obj (op W),
      ((stackFiniteLocallyFree_etalePullbackComparison g hX hX' F).val.app (op W)).hom b =
        stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
          (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p) := by
  have h1 := inducedEtale_app_unit g hX hX' _ _
    (stackFiniteLocallyFree_etalePullbackComparison g hX hX' F) V
    (stackFiniteLocallyFree_toEtaleSection F (op V) s)
  have h2 := congrArg (fun m : (sectionPairFunctor g hX hX').obj V ⟶ (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) =>
    m.hom.app (op W) p) h1
  have h3 := etalePullback_transpose_apply g hX hX' F V s W p
    (stackFiniteLocallyFree_toEtaleSection F (op V) s) rfl
  exact ⟨_, h2.symm.trans h3⟩

/-- The adjoint transpose of the étale pullback comparison sends a compatible
section's small étale realization, evaluated at a section pair `p`, to the small
étale realization of the pulled-back compatible section. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_transpose_apply
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    (show (sectionPairFunctor g hX hX').obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) from
      (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).homEquiv _ _
        (stackFiniteLocallyFree_etalePullbackComparison g hX hX' F)).val.app (op V)).hom
        (stackFiniteLocallyFree_toEtaleSection F (op V) s)).hom.app (op W) p =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W p) :=
  etalePullback_transpose_apply g hX hX' F V s W p
    (stackFiniteLocallyFree_toEtaleSection F (op V) s) rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the étale pullback comparison in the Cartesian module. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_naturality
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {M₀ M₁ : StackFiniteLocallyFreeModule X} (δ : M₀.carrier ⟶ M₁.carrier) :
    (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX')).map
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ)) ≫
        stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₁ =
      stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₀ ≫
        (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
          (stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap g δ)) := by
  have hMap {Y : StackInGroupoids.{u}} {N₀ N₁ : StackFiniteLocallyFreeModule Y}
      (f : N₀.carrier ⟶ N₁.carrier)
      (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N₀.carrier V.unop)) :
      ((stackFiniteLocallyFree_toEtaleMap f).val.app V).hom
          (stackFiniteLocallyFree_toEtaleSection N₀ V s) =
        stackFiniteLocallyFree_toEtaleSection N₁ V
          ((stackFiniteLocallyFree_toEtalePresheafMap f).app V s) := by
    apply stackFiniteLocallyFree_toEtaleMap_section f V s
    intro j
    exact (stackFiniteLocallyFree_toEtalePresheafMap_app_apply f V s j).symm
  have hDesc : stackFiniteLocallyFree_toEtaleMap δ ≫
        stackFiniteLocallyFree_toEtaleDesc M₁ _
          (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₁) =
      stackFiniteLocallyFree_toEtaleDesc M₀ _
          (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₀) ≫
        (SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap g δ)))) := by
    ext V t
    obtain ⟨s, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M₀ V).2 t
    show ((stackFiniteLocallyFree_toEtaleDesc M₁ _
          (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₁)).val.app V).hom
          (((stackFiniteLocallyFree_toEtaleMap δ).val.app V).hom
            (stackFiniteLocallyFree_toEtaleSection M₀ V s)) =
        ((((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap g δ))))).val.app V).hom
          (((stackFiniteLocallyFree_toEtaleDesc M₀ _
            (stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₀)).val.app V).hom
            (stackFiniteLocallyFree_toEtaleSection M₀ V s)))
    rw [hMap,
      stackFiniteLocallyFree_toEtaleDesc_app_toEtaleSection]
    erw [stackFiniteLocallyFree_toEtaleDesc_app_toEtaleSection]
    have hPre : ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (F : StackFiniteLocallyFreeModule X)
        (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop))
        (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj (op W)),
        (((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' F).app V).hom s').hom.app
            (op W) p =
          stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g F) (op W)
            (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V.unop s' W p) := by
      intro W F s' p
      delta stackFiniteLocallyFree_etalePullbackPreMap
      have laws := stackFiniteLocallyFree_etalePullbackPreMap_laws g hX hX' F
      refine (congrArg (fun m : (sectionPairFunctor g hX hX').obj V.unop ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F))) =>
          m.hom.app (op W) p)
        (presheafOfModules_mkHom_app_apply _ _
          (stackFiniteLocallyFree_etalePullbackAppFun g hX hX' F) laws.1 laws.2.1 laws.2.2
          V s')).trans ?_
      delta stackFiniteLocallyFree_etalePullbackAppFun
      exact rfl
    have hR : ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (p : ((sectionPairFunctor g hX hX').obj V.unop).obj.obj (op W)) (c : (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)))
        (t₀ : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)))).val.obj
          (op V.unop)),
        ((((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
            ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
              c)).val.app V).hom t₀).hom.app (op W) p =
          ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map
            c).hom.app (op W) (t₀.hom.app (op W) p) := by
      intro W p c t₀
      have h := congrArg (fun m => m.hom.app (op W) p)
        (inducedEtaleDirectImage_map_apply g hX hX' c V.unop t₀)
      exact h
    show (((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₁).app V).hom
        ((stackFiniteLocallyFree_toEtalePresheafMap δ).app V s) :
        (sectionPairFunctor g hX hX').obj V.unop ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)))) =
      ((((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap g δ))))).val.app V).hom
        (((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₀).app V).hom s) :
        (sectionPairFunctor g hX hX').obj V.unop ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁))))
    apply CategoryTheory.Sheaf.hom_ext
    apply CategoryTheory.NatTrans.ext
    funext W
    cases W with
    | op W =>
      apply ConcreteCategory.hom_ext
      intro p
      show (((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₁).app V).hom
          ((stackFiniteLocallyFree_toEtalePresheafMap δ).app V s)).hom.app (op W) p =
        ((((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap g δ))))).val.app V).hom
          (((stackFiniteLocallyFree_etalePullbackPreMap g hX hX' M₀).app V).hom s)).hom.app
          (op W) p
      rw [hPre, hR]
      erw [hPre]
      show stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M₁) (op W)
            (stackFiniteLocallyFree_etalePullbackSection g hX hX' M₁ V.unop
              ((stackFiniteLocallyFree_toEtalePresheafMap δ).app V s) W p) =
          ((stackFiniteLocallyFree_toEtaleMap
            (stackFiniteLocallyFree_pullbackMap g δ)).val.app (op W)).hom
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_pullback g M₀) (op W)
              (stackFiniteLocallyFree_etalePullbackSection g hX hX' M₀ V.unop s W p))
      rw [hMap]
      congr 1
      apply Subtype.ext
      funext j
      rw [stackFiniteLocallyFree_etalePullbackSection_apply,
        stackFiniteLocallyFree_toEtalePresheafMap_app_apply,
        stackFiniteLocallyFree_toEtalePresheafMap_app_apply,
        stackFiniteLocallyFree_pullbackMap_val,
        stackFiniteLocallyFree_etalePullbackSection_apply]
      exact (congrArg (fun m => m.hom
          (s.1 ((NatTrans.mapElements p.1.hom).obj j)))
        (δ.val.naturality (show (Pseudofunctor.CoGrothendieck.map g).obj
            (etaleElemToCoGroth W j) ⟶
            etaleElemToCoGroth V.unop ((NatTrans.mapElements p.1.hom).obj j) from
          { base := 𝟙 j.1.unop
            fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
              (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }).op)).symm
  have hcancel : sheafOfModules_restrictScalarsCancel (structureSheafComparison X)
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)))) ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
              (stackFiniteLocallyFree_toEtaleMap
                (stackFiniteLocallyFree_pullbackMap g δ))) =
        (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
            ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map
              ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
                ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
                  (stackFiniteLocallyFree_toEtaleMap
                    (stackFiniteLocallyFree_pullbackMap g δ))))) ≫
          sheafOfModules_restrictScalarsCancel (structureSheafComparison X)
            ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
              ((SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)))) := by
      ext V x
      rfl
  apply (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      stackFiniteLocallyFree_etalePullbackComparison_homEquiv,
      stackFiniteLocallyFree_etalePullbackComparison_homEquiv,
      Category.assoc, hcancel, ← Category.assoc, ← Functor.map_comp, ← Category.assoc,
      ← Functor.map_comp, hDesc, Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
