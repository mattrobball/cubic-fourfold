module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The small étale restriction of a Cartesian map vanishes exactly when its map on
compatible étale sections vanishes. -/
theorem stackFiniteLocallyFree_toEtaleMap_eq_zero_iff
    {Y : StackInGroupoids.{u}} {M N : StackFiniteLocallyFreeModule Y}
    (δ : M.carrier ⟶ N.carrier) :
    stackFiniteLocallyFree_toEtaleMap δ = 0 ↔
      stackFiniteLocallyFree_toEtalePresheafMap δ = 0 := by
  have hzero (F : StackFiniteLocallyFreeModule Y)
      (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ) :
      stackFiniteLocallyFree_toEtaleSection F V 0 = 0 := by
    let f : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V.unop) →+
        (stackFiniteLocallyFree_toEtale F).val.obj V :=
      AddMonoidHom.mk' (stackFiniteLocallyFree_toEtaleSection F V)
        (stackFiniteLocallyFree_toEtaleSection_add F V)
    exact f.map_zero
  have hmap (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V.unop)) :
      ((stackFiniteLocallyFree_toEtaleMap δ).val.app V).hom
          (stackFiniteLocallyFree_toEtaleSection M V s) =
        stackFiniteLocallyFree_toEtaleSection N V
          ((stackFiniteLocallyFree_toEtalePresheafMap δ).app V s) := by
    apply stackFiniteLocallyFree_toEtaleMap_section δ V s
    intro j
    exact (stackFiniteLocallyFree_toEtalePresheafMap_app_apply δ V s j).symm
  constructor
  · intro h
    ext V s
    apply (stackFiniteLocallyFree_toEtaleSection_bijective N V).1
    rw [PresheafOfModules.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply, hzero]
    have h' := hmap V s
    rw [h, Stacks.SheafOfModules.zero_val_app_apply] at h'
    exact h'.symm
  · intro h
    ext V t
    obtain ⟨s, rfl⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M V).2 t
    have h' := hmap V s
    rw [h, PresheafOfModules.zero_app] at h'
    change ((stackFiniteLocallyFree_toEtaleMap δ).val.app V).hom
        (stackFiniteLocallyFree_toEtaleSection M V s) =
      stackFiniteLocallyFree_toEtaleSection N V
        ((0 : (stackFiniteLocallyFree_etalePresheaf M.carrier).obj V ⟶
          (stackFiniteLocallyFree_etalePresheaf N.carrier).obj V).hom s) at h'
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, hzero] at h'
    rw [Stacks.SheafOfModules.zero_val_app_apply]
    exact h'

set_option backward.isDefEq.respectTransparency false in
/-- The map of compatible étale sections is zero precisely when every component is zero. -/
theorem stackFiniteLocallyFree_toEtalePresheafMap_eq_zero_iff
    {Y : StackInGroupoids.{u}} {M N : StackFiniteLocallyFreeModule Y}
    (δ : M.carrier ⟶ N.carrier) :
    stackFiniteLocallyFree_toEtalePresheafMap δ = 0 ↔
      ∀ (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V.unop))
        (j : V.unop.V.obj.Elements),
        (δ.val.app (op (etaleElemToCoGroth V.unop j))).hom (s.1 j) = 0 := by
  constructor
  · intro h V s j
    have he := stackFiniteLocallyFree_toEtalePresheafMap_app_apply δ V s j
    rw [h, PresheafOfModules.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply] at he
    exact he.symm
  · intro h
    ext V s
    apply Subtype.ext
    funext j
    rw [PresheafOfModules.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply,
      stackFiniteLocallyFree_toEtalePresheafMap_app_apply]
    exact h V s j

end HodgeAtoms.Stack
