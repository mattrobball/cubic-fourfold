module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness

/-!
# 2-cells between maps to the product of a group scheme and a stack
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Two maps to the product of a group scheme with a stack that have the same group component, and
stack components related by a 2-cell, are related by a 2-cell over the given one. -/
theorem exists_actionProductCell {S : Scheme.{u}} (G : Over S) (X : StackOver S)
    {A : StackInGroupoids.{u}} (m₁ m₂ : StackInGroupoids.Hom A (groupSchemeActionProduct G X).X)
    (e : m₁.vcomp (actFst (G := G) X.toBase) = m₂.vcomp (actFst (G := G) X.toBase))
    (b : Cell(A, X.X; m₁.vcomp (groupSchemeActionProjectionPseudofunctor G X),
      m₂.vcomp (groupSchemeActionProjectionPseudofunctor G X))) :
    ∃ s : Cell(A, (groupSchemeActionProduct G X).X; m₁, m₂),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s
        (groupSchemeActionProjectionPseudofunctor G X) = b :=
  exists_twoFibreProductCell (schemeOverStack G).toBase X.toBase m₁ m₂ e b

end HodgeAtoms
