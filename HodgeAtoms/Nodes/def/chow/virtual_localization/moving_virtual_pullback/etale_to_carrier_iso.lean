module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import TauCeti.RingTheory.Nagata

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

section UnitIso

variable {Y : StackInGroupoids.{u}}

/-- Because both `structurePresheaf Y` and `stackFiniteLocallyFree_etalePresheaf F.carrier` are
already sheaves on `Y_et`, the canonical unit `stackFiniteLocallyFree_toEtaleUnit F` is an
isomorphism of presheaves of modules. -/
theorem isIso_stackFiniteLocallyFree_toEtaleUnit (F : StackFiniteLocallyFreeModule Y) :
    IsIso (stackFiniteLocallyFree_toEtaleUnit F) :=
  stackFiniteLocallyFree_toEtaleUnit_isIso F

/-- Any morphism `η : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B`
descends uniquely along `stackFiniteLocallyFree_toEtaleUnit` to a morphism of small étale
restriction presheaves `stackFiniteLocallyFree_etalePresheaf A.carrier ⟶
stackFiniteLocallyFree_etalePresheaf B.carrier`. -/
def stackFiniteLocallyFree_etalePresheafMap_of_toEtale
    {A B : StackFiniteLocallyFreeModule Y}
    (η : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B) :
    stackFiniteLocallyFree_etalePresheaf A.carrier ⟶
      stackFiniteLocallyFree_etalePresheaf B.carrier :=
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit A
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit B
  let φ := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  stackFiniteLocallyFree_toEtaleUnit A ≫
    (PresheafOfModules.pushforward (F := 𝟭 _) φ).map
      ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).map η.val) ≫
    inv (stackFiniteLocallyFree_toEtaleUnit B)

theorem stackFiniteLocallyFree_etalePresheafMap_of_toEtale_id
    (A : StackFiniteLocallyFreeModule Y) :
    stackFiniteLocallyFree_etalePresheafMap_of_toEtale (𝟙 (stackFiniteLocallyFree_toEtale A)) =
      𝟙 (stackFiniteLocallyFree_etalePresheaf A.carrier) := by
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit A
  simp [stackFiniteLocallyFree_etalePresheafMap_of_toEtale]

theorem stackFiniteLocallyFree_etalePresheafMap_of_toEtale_comp
    {A B C : StackFiniteLocallyFreeModule Y}
    (η₁ : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B)
    (η₂ : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale C) :
    stackFiniteLocallyFree_etalePresheafMap_of_toEtale (η₁ ≫ η₂) =
      stackFiniteLocallyFree_etalePresheafMap_of_toEtale η₁ ≫
        stackFiniteLocallyFree_etalePresheafMap_of_toEtale η₂ := by
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit A
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit B
  letI := isIso_stackFiniteLocallyFree_toEtaleUnit C
  simp [stackFiniteLocallyFree_etalePresheafMap_of_toEtale, Functor.map_comp, Category.assoc]

end UnitIso

section SchemeChartEvaluation

variable {Y : StackInGroupoids.{u}}

/-- On an étale scheme chart `c`, compatible sections of a big-fppf module sheaf `M` over
`c.object` are in canonical additive bijection with sections of `M` at the tautological point
`etaleElemToCoGroth c.object (schemeChartElement c)`. -/
def evalAtSchemeChartAddEquiv
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    ModuleCat.sectionsSubmodule (etaleSectionsFunctor M c.object) ≃+
      M.val.obj (op (etaleElemToCoGroth c.object (schemeChartElement c))) where
  toFun s := s.1 (schemeChartElement c)
  invFun a :=
    ⟨fun j => M.val.presheaf.map (etaleElemHomToCoGroth c.object (schemeChartInitialHom c j)).op a,
      by
        intro j₁ j₂ f
        have hcomp : schemeChartInitialHom c j₁ ≫ f = schemeChartInitialHom c j₂ :=
          schemeChartInitialHom_unique c _
        show M.val.presheaf.map (etaleElemHomToCoGroth c.object f).op
            (M.val.presheaf.map (etaleElemHomToCoGroth c.object (schemeChartInitialHom c j₁)).op a) =
          M.val.presheaf.map (etaleElemHomToCoGroth c.object (schemeChartInitialHom c j₂)).op a
        rw [← hcomp]
        exact (etaleModuleMap_comp M c.object (schemeChartInitialHom c j₁) f a).symm⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    exact s.2 (schemeChartInitialHom c j)
  right_inv a := by
    show M.val.presheaf.map (etaleElemHomToCoGroth c.object
      (schemeChartInitialHom c (schemeChartElement c))).op a = a
    rw [schemeChartInitialHom_self]
    show (M.val.map (etaleElemHomToCoGroth c.object (𝟙 (schemeChartElement c))).op).hom a = a
    rw [etaleModuleMap_id]
    rfl
  map_add' _ _ := rfl

theorem evalAtSchemeChartAddEquiv_apply
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M c.object)) :
    evalAtSchemeChartAddEquiv M c s = s.1 (schemeChartElement c) := by
  simp [evalAtSchemeChartAddEquiv]

theorem evalAtSchemeChartAddEquiv_symm_apply
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : M.val.obj (op (etaleElemToCoGroth c.object (schemeChartElement c))))
    (j : c.object.V.obj.Elements) :
    ((evalAtSchemeChartAddEquiv M c).symm a).1 j =
      M.val.presheaf.map (etaleElemHomToCoGroth c.object (schemeChartInitialHom c j)).op a := by
  simp [evalAtSchemeChartAddEquiv]

/-- The additive map on sections at the tautological point of an étale scheme chart `c` induced
by a morphism `η : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B`. -/
def chartSectionMap_of_toEtale
    {A B : StackFiniteLocallyFreeModule Y}
    (η : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B)
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    A.carrier.val.obj (op (etaleElemToCoGroth c.object (schemeChartElement c))) →+
      B.carrier.val.obj (op (etaleElemToCoGroth c.object (schemeChartElement c))) :=
  (evalAtSchemeChartAddEquiv B.carrier c).toAddMonoidHom.comp
    (((stackFiniteLocallyFree_etalePresheafMap_of_toEtale η).app (op c.object)).hom.toAddMonoidHom.comp
      (evalAtSchemeChartAddEquiv A.carrier c).symm.toAddMonoidHom)

theorem chartSectionMap_of_toEtale_apply
    {A B : StackFiniteLocallyFreeModule Y}
    (η : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B)
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : A.carrier.val.obj (op (etaleElemToCoGroth c.object (schemeChartElement c)))) :
    chartSectionMap_of_toEtale η c a =
      evalAtSchemeChartAddEquiv B.carrier c
        (((stackFiniteLocallyFree_etalePresheafMap_of_toEtale η).app (op c.object)).hom
          ((evalAtSchemeChartAddEquiv A.carrier c).symm a)) := by
  simp only [chartSectionMap_of_toEtale]
  rfl

theorem chartSectionMap_of_toEtale_id
    (A : StackFiniteLocallyFreeModule Y)
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    chartSectionMap_of_toEtale (𝟙 (stackFiniteLocallyFree_toEtale A)) c = AddMonoidHom.id _ := by
  ext a
  rw [chartSectionMap_of_toEtale_apply, stackFiniteLocallyFree_etalePresheafMap_of_toEtale_id]
  simp

theorem chartSectionMap_of_toEtale_comp
    {A B C : StackFiniteLocallyFreeModule Y}
    (η₁ : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B)
    (η₂ : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale C)
    (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    chartSectionMap_of_toEtale (η₁ ≫ η₂) c =
      (chartSectionMap_of_toEtale η₂ c).comp (chartSectionMap_of_toEtale η₁ c) := by
  ext a
  simp only [AddMonoidHom.comp_apply]
  rw [chartSectionMap_of_toEtale_apply, chartSectionMap_of_toEtale_apply,
    chartSectionMap_of_toEtale_apply, stackFiniteLocallyFree_etalePresheafMap_of_toEtale_comp]
  simp

end SchemeChartEvaluation

end HodgeAtoms.Stack

