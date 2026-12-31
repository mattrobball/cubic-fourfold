module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_stack_action_quotient
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

/-!
# The equivariant quasi-coherent derived category

For a coherent action of a group scheme on an fppf stack, define the equivariant
quasi-coherent derived category on the algebraic quotient stack.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u





/-- The lisse-étale model of the `G`-equivariant quasi-coherent derived category of
`Y`. Apply `chartQcDerivedSubcategory` to the smooth chart site of `[Y/G]`. Here
quasi-coherence of a cohomology sheaf means local presentations on the lisse-étale
site itself. This is the model compared with the big étale Verdier quotient in
Stacks Project, Lemma 104.5.3 (Tag 07B9). -/
@[blueprint "equivariant_qcoh_derived_category"]
abbrev EquivariantQcohDerivedCategory {S : Scheme.{u}} (G : Grp (Over S))
    {Y : HodgeAtoms.StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {A : HodgeAtoms.CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}
    (Q : HodgeAtoms.CoherentStackActionQuotient A)
    (_hQ : IsAlgebraicStack (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X) :
    Type (u + 2) :=
  let quotient := StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2
  (chartQcDerivedSubcategory quotient.X.toSchPseudofunctor @Smooth).FullSubcategory

end HodgeAtoms.Stack
