module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restriction of Cartesian module morphisms to the small étale site is additive. -/
@[blueprint "stack_finite_locally_free_to_etale_map_add"]
theorem stackFiniteLocallyFree_toEtaleMap_add {Y : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule Y} (a b : M.carrier ⟶ N.carrier) :
    stackFiniteLocallyFree_toEtaleMap (a + b) =
      stackFiniteLocallyFree_toEtaleMap a + stackFiniteLocallyFree_toEtaleMap b := by
  have : (stackEtaleModuleSheafification Y).Additive := by
    let R := structureSheaf Y.toSchPseudofunctor
    let α := toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
    let adj₁ := PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) α
    let adj₂ := PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R.obj)
    have : (stackEtaleModuleSheafification Y).IsLeftAdjoint := (adj₁.comp adj₂).isLeftAdjoint
    have : PreservesBinaryBiproducts (stackEtaleModuleSheafification Y) :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    exact Functor.additive_of_preservesBinaryBiproducts _
  have hpre : stackFiniteLocallyFree_toEtalePresheafMap (a + b) =
      stackFiniteLocallyFree_toEtalePresheafMap a +
        stackFiniteLocallyFree_toEtalePresheafMap b := by
    ext U x
    apply Subtype.ext
    funext j
    rfl
  exact (congrArg (stackEtaleModuleSheafification Y).map hpre).trans
    (Functor.map_add (stackEtaleModuleSheafification Y))

end HodgeAtoms.Stack
