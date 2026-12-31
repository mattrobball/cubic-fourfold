module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Monotonicity of the predicate-enriched universal stable-map square from
[node:stable_map_universal_square_with] in its optional property. The fixed
base is `Spec ℂ` because `β` is the degree-two integral singular-homology
class of the complex points of `Y`; universes are zero as in the providers. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.stable_map_universal_square_extra_monotone"]
theorem stableMapUniversalSquareWithExtraMonotone
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {P Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    (hP : stableMapUniversalSquareWith Y n β (some P))
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B), P p q → Q p q) :
    stableMapUniversalSquareWith Y n β (some Q) := by
  -- `exists_extra_of_imp` keeps every comparison witness and replaces only `extra`.
  obtain ⟨_, hQ⟩ :=
    stableMapUniversalSquareWith_exists_extra_of_imp (Q := fun _ => Q) hP
      (fun p q hp => ⟨(), hPQ p q hp⟩)
  exact hQ

end HodgeAtoms.Stack
