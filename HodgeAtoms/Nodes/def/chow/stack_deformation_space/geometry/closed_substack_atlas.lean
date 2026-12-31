module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep

/-!
# A closed substack pulled back to a scheme atlas is itself represented by an atlas

If `V` is a closed substack of a stack and `t : h_U ⟶ X` is representable étale surjective,
the scheme-theoretic inverse image of `V` in `U` is a closed subscheme `J ⊆ U` whose map to
`V` is again representable étale surjective.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic inverse image of a closed substack along a representable étale
surjective scheme chart is an étale surjective atlas of the closed substack. -/
theorem closedSubstackInverseImageSchemeRep_atlas {B : Scheme.{u}} {X : StackOver B}
    (V : ClosedSubstack X.X) (U : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    ∃ (J : Scheme.{u}) (ιJ : J ⟶ U)
      (rJ : StackInGroupoids.Hom (schemeStack J) V.toStack),
      AlgebraicGeometry.IsClosedImmersion ιJ ∧
      IsTwoCartesian rJ (schemeStackMap ιJ) (V.inclusionOver X).left t ∧
      IsRepresentableWith (HoldsViaSome @Etale) rJ ∧
      IsRepresentableWith (HoldsViaSome @Surjective) rJ := by
  obtain ⟨J, ιJ, rJ, hi, hcart⟩ :=
    closedSubstackInverseImageSchemeRep V U t
  refine ⟨J, ιJ, rJ, hi, hcart, ?_, ?_⟩
  · exact isRepresentableWith_fst_of_isTwoCartesian hcart htE
  · exact isRepresentableWith_fst_of_isTwoCartesian hcart htS

end HodgeAtoms.Stack

