module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.top_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A presentation by a proper image of the top class transports across
equivalent source and target stacks, with the original substack recovered
by pullback along the inverse equivalence. -/
theorem chowProperPushforward_top_transport {k : Type u} [Field k]
    {X Y X' Y' : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hX' : IsSeparatedDMFiniteType X') (hY' : IsSeparatedDMFiniteType Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (p' : StackOver.Hom X' Y') (hp' : IsProperMorphismDMStacks hX' hY' p')
    (e : StackOver.Hom Y Y') (g : StackOver.Hom Y' Y) (hg : g.left.IsFiberwiseEquiv)
    (h : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp g.left)
      (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (l : StackOver.Hom X' X) (hl : l.left.IsFiberwiseEquiv)
    (w : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.left.vcomp p.left)
      (p'.left.vcomp g.left)) (I : ClosedSubstack Y.X) (i : ℤ)
    (hx : chowProperPushforward k i hX hY p hp
      (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) i) =
        closedSubstackFundamentalChowClass Y hY I i) :
    ∃ J : ClosedSubstack Y'.X, J.inverseImage e.left = I ∧
      chowProperPushforward k i hX' hY' p' hp'
        (closedSubstackFundamentalChowClass X' hX' (ClosedSubstack.top _) i) =
          closedSubstackFundamentalChowClass Y' hY' J i := by
  obtain ⟨_, fg, dg⟩ := equiv_isProper_flat_pureDimensionZero hY' hY g hg
  obtain ⟨_, fl, dl⟩ := equiv_isProper_flat_pureDimensionZero hX' hX l hl
  have sq : IsTwoCartesian l.left p'.left p.left g.left := by
    refine isTwoCartesian_of_isFiberwiseEquiv hl hg w.hom.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  refine ⟨I.inverseImage g.left, ?_, chowProperPushforward_top_baseChange hX hY hX' hY'
    p hp p' hp' g fg 0 dg l fl dl sq I i i (Int.add_zero i) hx⟩
  have := I.isClosedUnderIsomorphisms
  apply closedSubstack_eq_of_pointwise
  intro T x
  refine ((ClosedSubstack.mem_inverseImage_iff _ _ T x).trans
    (ClosedSubstack.mem_inverseImage_iff I g.left T _)).trans ?_
  exact (I.objects.prop T).prop_iff_of_iso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp h T)).app x)

end HodgeAtoms.Stack
