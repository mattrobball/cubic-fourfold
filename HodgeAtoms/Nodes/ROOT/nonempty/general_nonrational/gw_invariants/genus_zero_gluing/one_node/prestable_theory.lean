module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.slice_formula_for_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.identify_slice

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- **The obstruction theory of the stable maps over the stack of prestable curves.** The map `p` from the
stable maps to the stack `B` of prestable curves with `n` marks and the universal curve `q : C ⟶ B`,
with the relative obstruction theory given by the universal map to `Y`. -/
structure PrestableTheory (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) where
  /-- The stack of prestable curves. -/
  B : StackInGroupoids.{0}
  /-- The universal prestable curve. -/
  C : StackInGroupoids.{0}
  /-- The curve of a stable map. -/
  p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B
  /-- The projection of the universal curve. -/
  q : StackInGroupoids.Hom C B
  /-- The obstruction theory given by the universal map. -/
  theory : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3)
    (stableMapDMRealization Y n β) p q (TauCeti.Stack.twoFiberProduct.fst p q)
    (TauCeti.Stack.twoFiberProduct.snd p q) (twoFibreProductComm p q)
    (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
  universal : ∀ U : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
    (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
    U p q → stableMapUniversalSquareWith Y n β (some U)

/-- The stack of prestable curves over the complex numbers. -/
abbrev PrestableTheory.base {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) : StackOver (Spec (.of ℂ)) := ⟨T.B, T.theory.b⟩

end HodgeAtoms.Stack
