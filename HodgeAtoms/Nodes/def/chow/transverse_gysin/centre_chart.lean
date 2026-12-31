module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.centre_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_stack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
local notation "Cell(" A "," B ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The identity of `S` as a map over the base. -/
local notation "one(" S ")" => (𝟙 (StackOver.toOver S) : StackOver.Hom S S)

/-- Two maps into a closed substack with isomorphic composites are isomorphic. -/
theorem nonempty_iso_of_comp_closed {A N S : StackInGroupoids.{0}} (f g : StackInGroupoids.Hom A N)
    (i : StackInGroupoids.Hom N S) (hi : IsClosedImmersion i) (e : Cell(A, S; f.vcomp i, g.vcomp i)) :
    Cell(A, N; f, g) := by
  obtain ⟨e⟩ := e
  exact cancel_fullyFaithful_iso f g i (fun X => by
    obtain ⟨⟨T⟩⟩ := X
    have := (isClosedImmersion_fibrewise_fullyFaithful i hi T).1
    have := (isClosedImmersion_fibrewise_fullyFaithful i hi T).2
    exact Functor.FullyFaithful.ofFullyFaithful _) e

/-- A map to `S` over `B` defines a section of the base change of a separated map `S ⟶ B`, and this section is a
closed immersion. -/
theorem exists_closed_section {Q B S : StackOver S₀} (t : StackOver.Hom Q B) (h : StackOver.Hom S B)
    (hsep : IsRepresentableWith IsSeparatedHom h.left) (k : StackOver.Hom Q S)
    (e : Cell(Q.X, B.X; k.left.vcomp h.left, t.left)) :
    ∃ σ : StackOver.Hom Q (StackOver.twoFibreProduct t h), IsClosedImmersion σ.left ∧
      Cell(Q.X, Q.X; σ.left.vcomp (StackOver.twoFibreProductFst t h).left, 𝟙 Q.X.toSchPseudofunctor) := by
  obtain ⟨e⟩ := e
  obtain ⟨σ, ⟨e₁⟩, -⟩ := exists_twoFibreProduct_lift t h one(Q) k
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t.left ≪≫ e.symm⟩
  exact ⟨σ, isClosedImmersion_of_isSeparated_section_stack e₁
    (isRepresentableWith_fst_of_isTwoCartesian (twoFibreProduct_cartesian t h) hsep), ⟨e₁⟩⟩

/-- **The étale map to the centre.** Let `i : N ⟶ S` be a closed immersion and let `S ×_B B'` be étale over `N`.
Then `B' ×_B S` is étale over `S ×_S N`. -/
theorem exists_etale_centre_chart {B S N B' : StackOver S₀} (h : StackOver.Hom S B) (i : StackOver.Hom N S)
    (hi : IsClosedImmersion i.left) (j : StackOver.Hom B' B)
    (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) N.X)
    (hnE : IsRepresentableWith (HoldsViaSome @Etale) n)
    (hn : Cell(twoFibreProductStack h.left j.left, S.X; n.vcomp i.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left)) :
    ∃ m : StackOver.Hom (StackOver.twoFibreProduct j h) (StackOver.twoFibreProduct one(S) i),
      Cell((StackOver.twoFibreProduct j h).X, S.X; m.left.vcomp (StackOver.twoFibreProductFst one(S) i).left,
        (StackOver.twoFibreProductSnd j h).left) ∧
      IsRepresentableWith (HoldsViaSome @Etale) m.left := by
  let M := StackOver.twoFibreProduct j h
  let m₂ := StackOver.twoFibreProductSnd j h
  let y := StackOver.twoFibreProductFst one(S) i
  let y₂ := StackOver.twoFibreProductSnd one(S) i
  have hy : IsClosedImmersion y.left := isClosedImmersion_twoFibreProductFst i one(S) hi
  obtain ⟨κ, hκ, -, κ₁⟩ := isTwoCartesian_equiv_twoFibreProduct j h (StackOver.twoFibreProductFst j h) m₂
    (isTwoCartesian_swap (twoFibreProduct_cartesian j h))
  have hκE := isRepresentableEtale_of_isFiberwiseEquiv κ.left hκ
  have k₁ : Cell(M.X, S.X; (κ.left.vcomp n).vcomp i.left, m₂.left) := by
    obtain ⟨en⟩ := hn
    obtain ⟨κ₁⟩ := κ₁
    exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) κ.left n i.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) κ.left en ≪≫ κ₁⟩
  obtain ⟨l, el⟩ := exists_lift_of_closed m₂.left y.left hy fun T a => by
    obtain ⟨e⟩ := nonempty_iso_at k₁ T a
    obtain ⟨v, hv, -⟩ := (twoFibreProduct_cartesian one(S) i).exists_obj_of_iso
      (at(m₂.left,T).obj a) (at(n,T).obj (at(κ.left,T).obj a)) e.symm
    exact ⟨v, hv⟩
  obtain ⟨m, rfl⟩ := exists_over_hom y m₂ one(S) l
    (el.map fun e => e ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) m₂.left).symm)
  have hy₂ : IsRepresentableWith (HoldsViaSome @Etale) y₂.left := isRepresentableWith_fst_of_isTwoCartesian
    (isTwoCartesian_swap (twoFibreProduct_cartesian one(S) i))
    (isRepresentableEtale_of_isFiberwiseEquiv (X := S.X) (Y := S.X) _
      (StackInGroupoids.Hom.isFiberwiseEquiv_id S.X))
  obtain ⟨e⟩ := nonempty_iso_of_comp_closed (κ.left.vcomp n) (m.left.vcomp y₂.left) i.left hi (by
    obtain ⟨k₁⟩ := k₁
    obtain ⟨el⟩ := el
    obtain ⟨c⟩ := nonempty_iso_of_isTwoCartesian (twoFibreProduct_cartesian one(S) i)
    exact ⟨k₁ ≪≫ el.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m.left
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) y.left).symm ≪≫ c) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m.left y₂.left i.left).symm⟩)
  exact ⟨m, el, isRepresentableEtale_of_comp m.left y₂.left hy₂
    (isRepresentableWith_of_iso e (compositionRepresentableEtale κ.left n hκE hnE))⟩

end HodgeAtoms.Stack
