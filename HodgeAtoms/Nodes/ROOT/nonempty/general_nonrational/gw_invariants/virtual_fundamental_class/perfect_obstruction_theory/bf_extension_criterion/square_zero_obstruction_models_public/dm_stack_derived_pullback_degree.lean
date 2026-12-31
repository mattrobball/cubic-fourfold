module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

/-!
# The derived pullback along a morphism of Deligne-Mumford stacks is triangulated and right t-exact
-/

public section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The derived pullback of module sheaves along a morphism of Deligne-Mumford stacks is a
triangulated functor, and it sends objects with homology only in degrees at most `n` to such
objects, for every `n`. -/
theorem dmStackDerivedPullback_isTriangulated_isLE {X Y : StackInGroupoids.{u}}
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    (∃ _ : (dmStackDerivedPullback f hX hY).CommShift ℤ,
      (dmStackDerivedPullback f hX hY).IsTriangulated) ∧
    ∀ (n : ℤ) (K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))),
      K.IsLE n → ((dmStackDerivedPullback f hX hY).obj K).IsLE n := by
  have h := Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism f hX hY)
  rw [dmStackDerivedPullback_eq]
  exact ⟨h.1, h.2.1⟩

end HodgeAtoms.Stack
