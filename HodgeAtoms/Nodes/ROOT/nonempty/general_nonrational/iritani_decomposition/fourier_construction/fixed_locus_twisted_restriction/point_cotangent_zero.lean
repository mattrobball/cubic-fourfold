module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.descent_zero_of_section
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- A morphism from the stack of a scheme to itself that is the one given
by the identity of the scheme has zero relative cotangent object, for
every presentation and every choice of the two algebraicity proofs. -/
theorem bigJFixed_point_cotangent_zero (T : Scheme.{0})
    {f : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor}
    (hf : f = schemeStackMap (𝟙 T))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T) f)
    (hX : IsDeligneMumford (schemeStack T)) (hS : IsAlgebraicStack (schemeStack T)) :
    IsZero (B.cotangentObject hX hS) := by
  subst hf
  exact isZero_cotangentObject_id T B

end HodgeAtoms.Stack
