module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_row
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.unique
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

variable {W P : Over S₀} [LocallyOfFiniteType W.hom] [LocallyOfFiniteType P.hom] {g : W ⟶ P}
    [LocallyOfFiniteType g.left] {p : ℤ}
    {c : Stacks.Chow.BivariantClass C₀ G₀ W.hom P.hom g.left (Over.w g) p}

/-- The square of `T'` over `T` along `W ⟶ P`. -/
local notation "Sq(" a "," r "," b ")" => IsTwoCartesian (Over.Hom.left r) (Over.Hom.left b) (Over.Hom.left a)
  (Over.Hom.left (schemeOverStackMap g))

/-- Suppose a proper comparison to a base change is an equivalence on the indicated
opens. If the two restrictions form a cap pair, the cap of the first lift differs
from the proper image of the second lift by a class supported on the complement. -/
theorem bivariantOpenLift {T H R U V : StackOver S₀}
    (hT : IsSeparatedDMFiniteType T) (hH : IsSeparatedDMFiniteType H)
    (hR : IsSeparatedDMFiniteType R) (hU : IsSeparatedDMFiniteType U)
    (hV : IsSeparatedDMFiniteType V) (C : ClosedSubstack H.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver H))
    (hi : IsProperMorphismDMStacks hC hH (C.inclusionOver H))
    (hO : IsSeparatedDMFiniteType (C.openComplement H).1)
    (j : StackOver.Hom U T) (j₁ : StackOver.Hom V R)
    (hj : IsFlatMorphismDMStacks j.left) (hd : IsPureRelativeDimensionDMStacks j.left 0)
    (hj₁ : IsFlatMorphismDMStacks j₁.left) (hd₁ : IsPureRelativeDimensionDMStacks j₁.left 0)
    (hv : IsFlatMorphismDMStacks (C.openComplement H).2.left)
    (hdv : IsPureRelativeDimensionDMStacks (C.openComplement H).2.left 0)
    (f : StackOver.Hom R H) (t : StackOver.Hom V (C.openComplement H).1)
    (hf : IsProperMorphismDMStacks hR hH f) (ht : IsProperMorphismDMStacks hV hO t)
    (st : IsTwoCartesian j₁.left t.left f.left (C.openComplement H).2.left)
    {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom H T} {b : StackOver.Hom H (schemeOverStack W)}
    {u : StackOver.Hom U (schemeOverStack P)} {v : StackOver.Hom V U} {w : StackOver.Hom V (schemeOverStack W)}
    (o : StackOver.Hom (C.openComplement H).1 U)
    (d : StackOver.Hom (C.openComplement H).1 (schemeOverStack W))
    (so : IsTwoCartesian (C.openComplement H).2.left o.left r.left j.left)
    (sa : Cell(U,(schemeOverStack P);j.left.vcomp a.left,u.left))
    (sb : Cell((C.openComplement H).1,(schemeOverStack W);(C.openComplement H).2.left.vcomp b.left,d.left))
    (sv : IsTwoCartesian t.left v.left o.left (Over.Hom.left (𝟙 U.toOver)))
    (sw : Cell(V,(schemeOverStack W);t.left.vcomp d.left,w.left))
    (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) U) (he : e.left.IsFiberwiseEquiv)
    {k l : ℤ} {y : rationalChowGroup T.X k} {z : rationalChowGroup H.X l}
    (y₁ : rationalChowGroup R.X l) (hy : IsBivariantCap g c a r b y z)
    (hu : IsBivariantCap g c u v w
      (rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hU hT j hj 0 hd k y))
      (rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hV hR j₁ hj₁ 0 hd₁ l y₁))) :
    ∃ x, chowProperPushforward ℂ l hC hH (C.inclusionOver H) hi x =
      z - chowProperPushforward ℂ l hR hH f hf y₁ := by
  have h := IsBivariantCap.flatPullback hT hH hU hO hy X e he j (C.openComplement H).2 so sa sb
    hj hv 0 hd hdv
  have h' := h.transportDegrees (Int.add_zero k) (Int.add_zero l)
    (rationalChowReindex_heq (Int.add_zero k) _).symm
    (rationalChowReindex_heq (Int.add_zero l) _).symm
  have hpu := IsBivariantCap.properPushforward hU hO hU hV hu h.cartesian X e he
    (𝟙 U.toOver) t sv ⟨Pseudofunctor.StrongTrans.leftUnitor u.left⟩ sw (dmStackProperIdentity U hU) ht
  rw [(chowProperPushforward_id ℂ k hU).2, LinearMap.id_apply] at hpu
  have heq := IsBivariantCap.unique h.cartesian h' hpu
  have hbc := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
    hR hH hO hV f hf (C.openComplement H).2 hv 0 hdv j₁ hj₁ hd₁ t ht st l) y₁
  apply exists_chowProperPushforward_of_openComplement_eq_zero H C hH hC hO hi hv hdv
  rw [map_sub, sub_eq_zero]
  apply rationalChowReindex_injective (Int.add_zero l)
  exact heq.trans ((chowProperPushforward_reindex hV hO t ht (Int.add_zero l) _).trans
    (congrArg _ hbc.symm))

end HodgeAtoms.Stack
