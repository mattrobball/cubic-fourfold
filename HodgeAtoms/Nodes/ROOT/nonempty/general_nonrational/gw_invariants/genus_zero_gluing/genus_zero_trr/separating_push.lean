module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_chow_sum
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- A class placed in one degree of a graded family is the transported class in any equal degree. -/
theorem single_eq_reindex {X : StackInGroupoids.{0}} {a b : ℤ} (h : a = b) (x : rationalChowGroup X a) :
    (Pi.single a x : ∀ m : ℤ, rationalChowGroup X m) b = rationalChowReindex h x := by
  subst h
  rw [Pi.single_eq_same, rationalChowReindex_rfl]

/-- The image of the restriction of a class to one part of a partition, computed by a map isomorphic to the
composite. -/
theorem push_restriction_eq_single {X Z M : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
    (hZ : IsSeparatedDMFiniteType Z) (hM : IsSeparatedDMFiniteType M) (u : StackOver.Hom X Z)
    (hu : IsProperMorphismDMStacks hX hZ u) (fu : IsFlatMorphismDMStacks u.left)
    (zu : IsPureRelativeDimensionDMStacks u.left 0) (q : StackOver.Hom Z M)
    (hq : IsProperMorphismDMStacks hZ hM q) (p : StackOver.Hom X M) (hp : IsProperMorphismDMStacks hX hM p)
    (cell : Cell(X,M;u.left.vcomp q.left,p.left)) {k m n : ℤ} (hm : k = m) (w : rationalChowGroup Z.X k)
    (hn : k + ((0 : ℕ) : ℤ) = n) (c : rationalChowGroup X.X n)
    (hc : c = rationalChowReindex hn (rationalChowFlatPullback hX hZ u fu 0 zu k w)) :
    rationalChowReindex hm (chowProperPushforward ℂ k hZ hM q hq (chowProperPushforward ℂ k hX hZ u hu
      (rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hX hZ u fu 0 zu k w)))) =
      (Pi.single n (chowProperPushforward ℂ n hX hM p hp c) : ∀ m : ℤ, rationalChowGroup M.X m) m := by
  subst hc
  have h := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso hX hZ hM u q p hu hq hp cell k)
    (rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hX hZ u fu 0 zu k w))
  rw [LinearMap.comp_apply] at h
  rw [← h, single_eq_reindex (hn.symm.trans ((Int.add_zero k).trans hm)), chowProperPushforward_reindex,
    chowProperPushforward_reindex, rationalChowReindex_trans, rationalChowReindex_trans]
  rfl

/-- **The image of a class as a sum over a partition.** Let the stacks `X i` be a partition of `Z` over integral
schemes, by proper flat maps of relative dimension zero, and let `c i` be the restriction to `X i` of the class `w`
on `Z`. The image of `w` in `M` is the sum of the images of the classes `c i`. -/
theorem push_eq_sum_of_partition {I : Type} [Fintype I] {Z M : StackOver S₀} (hZ : IsSeparatedDMFiniteType Z)
    (hM : IsSeparatedDMFiniteType M) (X : I → StackOver S₀) (hX : ∀ i, IsSeparatedDMFiniteType (X i))
    (u : ∀ i, StackOver.Hom (X i) Z) (hu : ∀ i, IsProperMorphismDMStacks (hX i) hZ (u i))
    (fu : ∀ i, IsFlatMorphismDMStacks (u i).left) (zu : ∀ i, IsPureRelativeDimensionDMStacks (u i).left 0)
    (part : ∀ T : Over S₀, IsIntegral T.left →
      ∀ v : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) Z,
      ∃ i, (StackOver.twoFibreProductFst v (u i)).left.IsFiberwiseEquiv ∧
        ∀ j, j ≠ i → IsEmpty (StackPoints (StackOver.twoFibreProduct v (u j)).X))
    (q : StackOver.Hom Z M) (hq : IsProperMorphismDMStacks hZ hM q) (p : ∀ i, StackOver.Hom (X i) M)
    (hp : ∀ i, IsProperMorphismDMStacks (hX i) hM (p i))
    (cell : ∀ i, Cell((X i),M;(u i).left.vcomp q.left,(p i).left)) {k m : ℤ} (hm : k = m)
    (w : rationalChowGroup Z.X k) (n : I → ℤ) (c : ∀ i, rationalChowGroup (X i).X (n i))
    (hn : ∀ i, k + ((0 : ℕ) : ℤ) = n i)
    (hc : ∀ i, c i = rationalChowReindex (hn i) (rationalChowFlatPullback (hX i) hZ (u i) (fu i) 0 (zu i) k w)) :
    rationalChowReindex hm (chowProperPushforward ℂ k hZ hM q hq w) =
      ∑ i, (Pi.single (n i) (chowProperPushforward ℂ (n i) (hX i) hM (p i) (hp i) (c i)) :
        ∀ m : ℤ, rationalChowGroup M.X m) m := by
  have h := qrrClopenSum hZ X hX u hu fu zu part (fun T v i => isFlat_and_pure_of_isTwoCartesian_left
    (isTwoCartesian_swap (twoFibreProduct_cartesian v (u i))) (fu i) (zu i)) k w
  refine (congrArg (fun x => rationalChowReindex hm (chowProperPushforward ℂ k hZ hM q hq x)) h).trans ?_
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => push_restriction_eq_single (hX i) hZ hM (u i) (hu i) (fu i) (zu i) q hq
    (p i) (hp i) (cell i) hm w (hn i) (c i) (hc i)

end HodgeAtoms.Stack
