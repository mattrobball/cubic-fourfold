module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_lft_atlas_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_lft_atlas_chart_lft
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite-type atlas presentation remains locally of finite type after base change to a
scheme mapping to the target stack. -/
@[blueprint "stack_base_change_lft_good_atlas"]
theorem stack_base_change_lft_good_atlas
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (hPresentation :
      ∃ (V : SmoothAtlas S.toSchPseudofunctor)
        (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor),
        LocallyOfFiniteType
          ((⟨twoFibreProductStack p V.map,
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A))
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S) :
    ∃ (A' : SmoothAtlas (twoFibreProductStack p t).toSchPseudofunctor),
      LocallyOfFiniteType
        ((⟨twoFibreProductStack p t,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).atlasStr A') := by
  obtain ⟨V, A, hA⟩ := hPresentation
  obtain ⟨A', Z, q, v, a, r, hPull, hq, hMap⟩ :=
    stack_base_change_lft_atlas_chart p V A t
  have hLft := stack_base_change_lft_atlas_chart_lft
    ((⟨twoFibreProductStack p V.map,
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)
    hA v a r hPull q hq
  refine ⟨A', ?_⟩
  rw [hMap]
  exact hLft

end HodgeAtoms.Stack
