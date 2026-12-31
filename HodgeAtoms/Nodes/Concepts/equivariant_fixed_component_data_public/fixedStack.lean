module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option quotPrecheck false in
local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))


namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

/-- The component as a stack over the field. It is transparent, so that the trivial action on
the component is an action on it. -/
abbrev fixedStack : StackOver (Spec (CommRingCat.of k)) := OnBase D.inclusion.stack





end EquivariantFixedComponentData

end HodgeAtoms
