module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map `id_G ×_S f` preserves the first projection and induces `f` on the second
projection, as equalities of morphisms of the underlying stacks in groupoids. -/
@[blueprint "group_scheme_action_product_map_projections"]
theorem groupSchemeActionProductMap_projections {S : Scheme.{u}} (G : Over S)
    {X Y : StackOver S} (f : StackOver.Hom Y X) :
    (groupSchemeActionProductMap G f).left ≫ actFst (G := G) X.toBase =
        actFst (G := G) Y.toBase ∧
      (groupSchemeActionProductMap G f).left ≫ groupSchemeActionProjectionPseudofunctor G X =
        groupSchemeActionProjectionPseudofunctor G Y ≫ f.left := by
  exact ⟨groupSchemeActionProductMap_left_fst G f, groupSchemeActionProductMap_left_snd G f⟩

end HodgeAtoms.Stack
