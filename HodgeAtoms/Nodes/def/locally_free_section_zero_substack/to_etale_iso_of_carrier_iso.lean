module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pulling back a carrier isomorphism of `StackFiniteLocallyFreeModule`s along any morphism of
stacks yields a carrier isomorphism of their pullbacks. -/
def stackFiniteLocallyFree_pullbackCarrierIso {W Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {A B : StackFiniteLocallyFreeModule Z}
    (e : A.carrier ≅ B.carrier) :
    (stackFiniteLocallyFree_pullback p A).carrier ≅
      (stackFiniteLocallyFree_pullback p B).carrier where
  hom := stackFiniteLocallyFree_pullbackMap p e.hom
  inv := stackFiniteLocallyFree_pullbackMap p e.inv
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    change (stackFiniteLocallyFree_pullbackMap p e.hom).val ≫
      (stackFiniteLocallyFree_pullbackMap p e.inv).val = 𝟙 _
    rw [stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val,
      ← Functor.map_comp]
    have h : e.hom.val ≫ e.inv.val = 𝟙 A.carrier.val := congrArg SheafOfModules.Hom.val e.hom_inv_id
    simp only [h, CategoryTheory.Functor.map_id]
    congr 1
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    change (stackFiniteLocallyFree_pullbackMap p e.inv).val ≫
      (stackFiniteLocallyFree_pullbackMap p e.hom).val = 𝟙 _
    rw [stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val,
      ← Functor.map_comp]
    have h : e.inv.val ≫ e.hom.val = 𝟙 B.carrier.val := congrArg SheafOfModules.Hom.val e.inv_hom_id
    simp only [h, CategoryTheory.Functor.map_id]
    congr 1

/-- A carrier isomorphism of `StackFiniteLocallyFreeModule`s induces an isomorphism of their small
étale sheaves of modules. -/
def stackFiniteLocallyFree_toEtaleIso_of_carrierIso {Y : StackInGroupoids.{u}}
    {A B : StackFiniteLocallyFreeModule Y} (e : A.carrier ≅ B.carrier) :
    stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B where
  hom := stackFiniteLocallyFree_toEtaleMap e.hom
  inv := stackFiniteLocallyFree_toEtaleMap e.inv
  hom_inv_id := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.hom_inv_id, stackFiniteLocallyFree_toEtaleMap_id]
  inv_hom_id := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.inv_hom_id, stackFiniteLocallyFree_toEtaleMap_id]

end HodgeAtoms
