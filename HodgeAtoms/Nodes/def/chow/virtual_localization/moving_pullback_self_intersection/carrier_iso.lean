module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.chern_split
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift3

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Pulling back a carrier isomorphism of `StackFiniteLocallyFreeModule`s along any morphism of
stacks yields a carrier isomorphism of their pullbacks. -/
def stackFiniteLocallyFree_pullbackCarrierIsoAux {W Z : StackInGroupoids.{u}}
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
    have h : e.hom.val ≫ e.inv.val = 𝟙 A.carrier.val :=
      congrArg SheafOfModules.Hom.val e.hom_inv_id
    rw [h]
    exact CategoryTheory.Functor.map_id _ _
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    change (stackFiniteLocallyFree_pullbackMap p e.inv).val ≫
      (stackFiniteLocallyFree_pullbackMap p e.hom).val = 𝟙 _
    rw [stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val,
      ← Functor.map_comp]
    have h : e.inv.val ≫ e.hom.val = 𝟙 B.carrier.val :=
      congrArg SheafOfModules.Hom.val e.inv_hom_id
    rw [h]
    exact CategoryTheory.Functor.map_id _ _

/-- A carrier isomorphism of `StackFiniteLocallyFreeModule`s induces an isomorphism of their small
étale sheaves of modules. -/
def stackFiniteLocallyFree_toEtaleIso_of_carrierIsoAux {Y : StackInGroupoids.{u}}
    {A B : StackFiniteLocallyFreeModule Y} (e : A.carrier ≅ B.carrier) :
    stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B where
  hom := stackFiniteLocallyFree_toEtaleMap e.hom
  inv := stackFiniteLocallyFree_toEtaleMap e.inv
  hom_inv_id := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  inv_hom_id := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, e.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]

end HodgeAtoms

namespace HodgeAtoms.Stack

/-- Isomorphic constant-rank finite locally free modules on a separated finite-type DM stack
(iso on the small étale site) have identical Chern operations in every degree: a small-site
isomorphism lifts to a carrier isomorphism (`etaleIso_carrierIso`), isomorphic modules have
the same total Chern series (`chernTotalSeries_congr_iso`), and the total series determines
the operations (`chernOperationsDMStacks_eq_of_chernTotalSeries_eq`). -/
theorem chernOperationsDMStacks_eq_of_toEtale_isoAux {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (A B : StackFiniteLocallyFreeModule Y.X) (s : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = s)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = s)
    (e : stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B)
    (j : ℕ) (m : ℤ) (g : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY A s rankA j m g =
      chernOperationsDMStacks Y hY B s rankB j m g := by
  have htot : chernTotalSeries Y hY A s rankA = chernTotalSeries Y hY B s rankB :=
    chernTotalSeries_congr_iso A B s s rankA rankB
      (etaleIso_carrierIso Y hY.1 A B rankA rankB e)
  have hmap := chernOperationsDMStacks_eq_of_chernTotalSeries_eq A B s s rankA rankB htot j m
  rw [hmap]

end HodgeAtoms.Stack
