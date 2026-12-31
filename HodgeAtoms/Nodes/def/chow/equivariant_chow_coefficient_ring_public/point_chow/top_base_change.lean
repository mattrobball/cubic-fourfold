module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A proper presentation of a closed substack class by a whole fundamental
class persists after flat base change, in the shifted degree. -/
theorem chowProperPushforward_top_baseChange {k : Type u} [Field k]
    {X Y X' Y' : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hX' : IsSeparatedDMFiniteType X') (hY' : IsSeparatedDMFiniteType Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (p' : StackOver.Hom X' Y') (hp' : IsProperMorphismDMStacks hX' hY' p')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom X' X) (hg' : IsFlatMorphismDMStacks g'.left)
    (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (hsq : IsTwoCartesian g'.left p'.left p.left g.left)
    (J : ClosedSubstack Y.X) (i d : ℤ) (hd : i + (n : ℤ) = d)
    (hx : chowProperPushforward k i hX hY p hp
      (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) i) =
        closedSubstackFundamentalChowClass Y hY J i) :
    chowProperPushforward k d hX' hY' p' hp'
      (closedSubstackFundamentalChowClass X' hX' (ClosedSubstack.top _) d) =
        closedSubstackFundamentalChowClass Y' hY' (J.inverseImage g.left) d := by
  subst d
  have htop {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B) :
      (ClosedSubstack.top B).inverseImage f = ClosedSubstack.top A := by
    apply closedSubstack_eq_of_pointwise
    intro T x
    rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.top_objects_prop,
      ClosedSubstack.top_objects_prop]
    exact Iff.rfl
  have h := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
    hX hY hY' hX' p hp g hg n hgn g' hg' hg'n p' hp' hsq i)
    (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) i)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx,
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hY' hY g hg hgn J,
    rationalChowFlatPullback_closedSubstackFundamentalChowClass hX' hX g' hg' hg'n
      (ClosedSubstack.top _)] at h
  exact (congrArg (fun V => chowProperPushforward k (i+n) hX' hY' p' hp'
    (closedSubstackFundamentalChowClass X' hX' V (i+n)))
    (htop (A := X'.X) (B := X.X) g'.left).symm).trans h.symm

end HodgeAtoms.Stack
