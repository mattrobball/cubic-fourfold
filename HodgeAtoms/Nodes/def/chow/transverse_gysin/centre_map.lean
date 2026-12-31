module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "Iso(" A "," B ";" f "," g ")" => @Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g

/-- A map into a closed substack: a map `t : A ⟶ S` all of whose objects lie in the closed substack `N`
factors through `N`. -/
theorem exists_lift_of_closed {A S N : StackInGroupoids.{0}} (t : StackInGroupoids.Hom A S)
    (i : StackInGroupoids.Hom N S) (hi : IsClosedImmersion i)
    (h : ∀ (T : Scheme.{0}) (a : A.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ ν : N.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (at(i,T).obj ν ≅ at(t,T).obj a)) :
    ∃ l : StackInGroupoids.Hom A N, Nonempty (Iso(A, S; l.vcomp i, t)) :=
  exists_strongTrans_lift_of_fullyFaithful t i
    (fun X => by
      obtain ⟨⟨T⟩⟩ := X
      have := (isClosedImmersion_fibrewise_fullyFaithful i hi T).1
      have := (isClosedImmersion_fibrewise_fullyFaithful i hi T).2
      exact Functor.FullyFaithful.ofFullyFaithful _)
    fun X a => by
      obtain ⟨⟨T⟩⟩ := X
      exact h T a

/-- **The étale map to the inverse image of the centre.** Let `x : X ⟶ S` be a map over `B`, let `i : N ⟶ S`
be a closed immersion and let `S ×_B B'` be étale over `N`. A stack étale over `X ×_B B'` is étale over the
inverse image of `N` in `X`. -/
theorem exists_etale_centre_map {X B S N B' Q : StackOver S₀} (p : StackOver.Hom X B)
    (x : StackOver.Hom X S) (h : StackOver.Hom S B)
    (ep : Nonempty (Iso(X.X, B.X; x.left.vcomp h.left, p.left)))
    (i : StackOver.Hom N S) (hi : IsClosedImmersion i.left)
    (j : StackOver.Hom B' B) (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hnE : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hn : Nonempty (Iso(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left)))
    (g : StackOver.Hom Q X)
    (hm : ∃ m : StackInGroupoids.Hom Q.X (StackOver.twoFibreProduct p j).X,
      IsRepresentableWith (HoldsViaSome @Etale) m ∧
      Nonempty (Iso(Q.X, X.X; m.vcomp (StackOver.twoFibreProductFst p j).left, g.left))) :
    ∃ u : StackOver.Hom Q (StackOver.twoFibreProduct x i),
      Nonempty (Iso(Q.X, X.X; u.left.vcomp (StackOver.twoFibreProductFst x i).left, g.left)) ∧
      IsRepresentableWith (HoldsViaSome @Etale) u.left := by
  obtain ⟨ep⟩ := ep
  obtain ⟨en⟩ := hn
  let z := StackOver.twoFibreProductFst x i
  have hz : IsClosedImmersion z.left := isClosedImmersion_twoFibreProductFst i x hi
  have zff := isClosedImmersion_fibrewise_fullyFaithful z.left hz
  have iff_ := isClosedImmersion_fibrewise_fullyFaithful i.left hi
  obtain ⟨w, hw, -⟩ := exists_isTwoCartesian_of_paste (isTwoCartesian_swap (twoFibreProduct_cartesian h j))
    ep (isTwoCartesian_swap (twoFibreProduct_cartesian p j))
  have hw' := nonempty_iso_of_isTwoCartesian hw
  obtain ⟨ψ, ⟨eψ⟩⟩ := exists_lift_of_closed (StackOver.twoFibreProductFst p j).left z.left hz fun T a => by
    obtain ⟨e₁⟩ := nonempty_iso_at hw' T a
    obtain ⟨e₂⟩ := nonempty_iso_at ⟨en⟩ T (at(w,T).obj a)
    obtain ⟨y, hy, -⟩ := (twoFibreProduct_cartesian x i).exists_obj_of_iso
      (at((StackOver.twoFibreProductFst p j).left,T).obj a) (at(n,T).obj (at(w,T).obj a))
      (e₁.symm ≪≫ e₂.symm)
    exact ⟨y, hy⟩
  have cart : IsTwoCartesian ψ w (StackOver.twoFibreProductSnd x i).left n := by
    obtain ⟨eR⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian x i)
    exact isTwoCartesian_cancel_full (fun b => ⟨(zff b.as.unop).2, (zff b.as.unop).1⟩)
      (fun b => ⟨(iff_ b.as.unop).2, (iff_ b.as.unop).1⟩) eR
      (isTwoCartesian_of_iso_top_bot eψ.symm en.symm (isTwoCartesian_swap hw))
  have hψ : IsRepresentableWith (HoldsViaSome @Etale) ψ := isRepresentableWith_fst_of_isTwoCartesian cart hnE
  obtain ⟨l, hd, ⟨el⟩⟩ := hm
  let e : Iso(Q.X, X.X; (l.vcomp ψ).vcomp z.left, g.left) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) l ψ z.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l eψ ≪≫ el
  obtain ⟨u, hu⟩ := exists_over_hom z g (𝟙 X.toOver) (l.vcomp ψ)
    ⟨e ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g.left).symm⟩
  refine ⟨u, ?_, ?_⟩
  · rw [hu]
    exact ⟨e⟩
  · rw [hu]
    exact compositionRepresentableEtale l ψ hd hψ

end HodgeAtoms.Stack
