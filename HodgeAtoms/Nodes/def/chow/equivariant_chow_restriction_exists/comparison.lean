module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport the source of a closed immersion through a fibrewise equivalence. -/
theorem isClosedImmersion_of_equiv_source {S : Scheme.{u}} {A B C : StackOver S}
    (e : StackOver.Hom A B) (he : e.left.IsFiberwiseEquiv)
    (i : StackOver.Hom A C) (j : StackOver.Hom B C) (hi : IsClosedImmersion i.left)
    (h : Nonempty (@Iso (A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.left.vcomp j.left) i.left)) :
    IsClosedImmersion j.left := by
  obtain ⟨f, hf, ⟨η⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  obtain ⟨α⟩ := h
  have cell : @Iso (B.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.left.vcomp i.left) j.left :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f.left α.symm ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) η j.left ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) j.left
  exact (isClosedImmersion_iff_isRepresentableWith _).mpr
    (isRepresentableWith_of_iso cell ((isClosedImmersion_iff_isRepresentableWith _).mp
      (IsClosedImmersion.precomp_fiberwiseEquiv f.left hf i.left hi)))

/-- A Cartesian comparison of two closed substacks and a Cartesian comparison
of their equivalent models give a Cartesian square of the equivalences. -/
theorem isTwoCartesian_transport_closed_centres {S : Scheme.{u}}
    {A B C D X Y : StackOver S}
    (a : StackOver.Hom A X) (b : StackOver.Hom B X)
    (c : StackOver.Hom C Y) (d : StackOver.Hom D Y)
    (e : StackOver.Hom A B) (f : StackOver.Hom C D)
    (q : StackOver.Hom A C) (r : StackOver.Hom B D) (p : StackOver.Hom X Y)
    (ha : IsClosedImmersion a.left) (hc : IsClosedImmersion c.left)
    (he : e.left.IsFiberwiseEquiv) (hf : f.left.IsFiberwiseEquiv)
    (h₁ : Nonempty (@Iso (A.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.left.vcomp b.left) a.left))
    (h₂ : Nonempty (@Iso (C.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.left.vcomp d.left) c.left))
    (hq : IsTwoCartesian q.left a.left c.left p.left)
    (hr : IsTwoCartesian r.left b.left d.left p.left) :
    IsTwoCartesian q.left e.left f.left r.left := by
  have hb := isClosedImmersion_of_equiv_source e he a b ha h₁
  have hd := isClosedImmersion_of_equiv_source f hf c d hc h₂
  apply isTwoCartesian_swap
  exact isTwoCartesian_cancel_full
    (fun U => (isClosedImmersion_fibrewise_fullyFaithful b.left hb U.as.unop).symm)
    (fun U => (isClosedImmersion_fibrewise_fullyFaithful d.left hd U.as.unop).symm)
    (isTwoCartesian_swap hr).twoCell.some
    (isTwoCartesian_of_iso_top_bot h₁.some.symm h₂.some.symm (isTwoCartesian_swap hq))

end HodgeAtoms.Stack
