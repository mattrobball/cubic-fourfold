module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A morphism between scheme stacks is induced, up to an invertible modification, by a scheme
morphism. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.scheme_map"]
theorem chartRegularRep_openRestriction_schemeMap {U V : Scheme.{u}}
    (φ : StackInGroupoids.Hom (schemeStack U) (schemeStack V)) :
    ∃ γ : U ⟶ V,
      Nonempty (Pseudofunctor.StrongTrans.Modification φ
        (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map γ))) := by
  let f : yoneda.obj U ⟶ yoneda.obj V := homOfStrongTrans φ
  let γ : U ⟶ V := CategoryTheory.Yoneda.fullyFaithful.preimage f
  have hγ : yoneda.map γ = f := by
    exact CategoryTheory.Yoneda.fullyFaithful.map_preimage f
  refine ⟨γ, ?_⟩
  have hIso : Iso (C := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V))
      (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map γ)) φ := by
    rw [hγ]
    exact mapNatTransHomOfStrongTransIso φ
  exact ⟨hIso.inv.as⟩

end HodgeAtoms.Stack.IntegralSubstack
