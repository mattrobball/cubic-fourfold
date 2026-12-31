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


import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.pullback_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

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

/-- A square of stacks commuting up to a specified cell is Cartesian if the
two horizontal arrows are equivalences. -/
theorem bivariantPresentationSquare {A B C D : StackOver S₀}
    {t : StackOver.Hom A B} {l : StackOver.Hom A C}
    {r : StackOver.Hom B D} {b : StackOver.Hom C D}
    (ht : t.left.IsFiberwiseEquiv) (hb : b.left.IsFiberwiseEquiv)
    (h : Cell(A,D;t.left.vcomp r.left,l.left.vcomp b.left)) :
    IsTwoCartesian t.left l.left r.left b.left := by
  obtain ⟨i⟩ := h
  exact isTwoCartesian_of_isFiberwiseEquiv ht hb i.hom.as
    (fun U => ⟨i.inv.as.app U, congrArg (fun x => x.as.app U) i.hom_inv_id,
      congrArg (fun x => x.as.app U) i.inv_hom_id⟩)

/-- A map between stacks with given scheme presentations is represented by a
scheme map, and the comparison is a Cartesian square. -/
theorem bivariantPresentationMap {A B : Over S₀} {Y T : StackOver S₀}
    (e : StackOver.Hom (schemeOverStack A) Y) (he : e.left.IsFiberwiseEquiv)
    (d : StackOver.Hom (schemeOverStack B) T) (hd : d.left.IsFiberwiseEquiv)
    (f : StackOver.Hom Y T) :
    ∃ q : A ⟶ B, Cell((schemeOverStack A),T;(schemeOverStackMap q).left.vcomp d.left,e.left.vcomp f.left) ∧
      IsTwoCartesian e.left (schemeOverStackMap q).left f.left d.left := by
  obtain ⟨i, _, ⟨hi⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d hd
  let p := cmp(e,f;(schemeOverStack A),T)
  obtain ⟨q,hq⟩ := exists_schemeOverStackMap cmp(p,i;(schemeOverStack A),(schemeOverStack B))
  have h : p.left.vcomp i.left = (schemeOverStackMap q).left := congrArg Over.Hom.left hq
  have cell : Cell((schemeOverStack A),T;(schemeOverStackMap q).left.vcomp d.left,e.left.vcomp f.left) := by
    rw [← h]
    exact ⟨Pseudofunctor.StrongTrans.associator p.left i.left d.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p.left hi ≪≫
      Pseudofunctor.StrongTrans.rightUnitor p.left⟩
  exact ⟨q, cell, bivariantPresentationSquare he hd ⟨cell.some.symm⟩⟩

/-- Reversing both equivalences in a commuting square gives a commuting square. -/
theorem bivariantPresentationTransport {𝒞 : Type*} [Bicategory 𝒞] {A B C D : 𝒞}
    (e : A ⟶ B) (d : C ⟶ D) (i : B ⟶ A) (j : D ⟶ C) (s : A ⟶ C) (r : B ⟶ D)
    (h : e ≫ r ≅ s ≫ d) (hi : i ≫ e ≅ 𝟙 B) (hj : d ≫ j ≅ 𝟙 C) :
    Nonempty (i ≫ s ≅ r ≫ j) := by
  exact ⟨(ρ_ _).symm ≪≫ Bicategory.whiskerLeftIso (i ≫ s) hj.symm ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso
      ((α_ i s d) ≪≫ Bicategory.whiskerLeftIso i h.symm ≪≫ (α_ i e r).symm ≪≫
        Bicategory.whiskerRightIso hi r ≪≫ λ_ r) j⟩

/-- Any witnessed bivariant cap already exhibits a Cartesian test square. -/
theorem IsBivariantCap.cartesian {T T' : StackOver S₀} {a : StackOver.Hom T (schemeOverStack P)}
    {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)}
    {k l : ℤ} {x : rationalChowGroup T.X k} {x' : rationalChowGroup T'.X l}
    (h : IsBivariantCap g c a r b x x') : Sq(a,r,b) := by
  obtain ⟨X, u, hu, _, e, e', _, _, _, _, _, _, _, he, he', ⟨ha⟩, ⟨hb⟩, hr, _⟩ :=
    (isBivariantCap_iff g c a r b x x').1 h
  let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
  let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  let v : X₂ ⟶ X₁ := Over.homMk (pullback.snd g.left u) (by
    change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  obtain ⟨i, hi, ⟨ie⟩, ⟨ei⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  obtain ⟨j, hj, ⟨je⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e' he'
  have hc := bivariantPresentationSquare (l := r) (r := schemeOverStackMap v) hj hi
    (bivariantPresentationTransport (𝒞 := SchPseudofunctor.{0}) e'.left e.left j.left i.left
      (schemeOverStackMap v).left r.left hr.some je ei)
  have h₀ : IsTwoCartesian (schemeStackMap (pullback.fst g.left u)) (schemeOverStackMap v).left
      (schemeOverStackMap g).left (schemeStackMap u) := by
    rw [schemeOverStackMap_left, schemeOverStackMap_left]
    exact HodgeAtoms.isTwoCartesian_of_squareAt
      (HodgeAtoms.nonempty_twoCartesianSquareAt_schemeStackMap (IsPullback.of_hasPullback g.left u)).some
  apply isTwoCartesian_swap
  refine isTwoCartesian_paste_left h₀ hc ?_ ?_
  · exact HodgeAtoms.hom_schemeStack_eq_of_iso
      ((Pseudofunctor.StrongTrans.leftUnitor b.left).symm ≪≫
       Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) je.symm b.left ≪≫
       Pseudofunctor.StrongTrans.associator j.left e'.left b.left ≪≫
       Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j.left hb)
  · exact HodgeAtoms.hom_schemeStack_eq_of_iso
      ((Pseudofunctor.StrongTrans.leftUnitor a.left).symm ≪≫
       Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ie.symm a.left ≪≫
       Pseudofunctor.StrongTrans.associator i.left e.left a.left ≪≫
       Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i.left ha)

end HodgeAtoms.Stack
