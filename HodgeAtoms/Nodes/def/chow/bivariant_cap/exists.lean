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

/-- A presentation over a scheme induces a presentation of the two-pullback. -/
theorem bivariantCapPullback {T T' : StackOver S₀} {a : StackOver.Hom T (schemeOverStack P)}
    {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)}
    (hs : Sq(a,r,b)) (X : Scheme.{0}) (u : X ⟶ P.left) :
      let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
      let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
      let v : X₂ ⟶ X₁ := Over.homMk (pullback.snd g.left u) (by
        change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
        rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
      ∀ (e : StackOver.Hom (schemeOverStack X₁) T), e.left.IsFiberwiseEquiv →
        e.left.vcomp a.left = schemeStackMap u →
        ∃ e' : StackOver.Hom (schemeOverStack X₂) T', e'.left.IsFiberwiseEquiv ∧
          Cell((schemeOverStack X₂),(schemeOverStack W);e'.left.vcomp b.left,schemeStackMap (pullback.fst g.left u)) ∧
          Cell((schemeOverStack X₂),T;e'.left.vcomp r.left,(schemeOverStackMap v).left.vcomp e.left) := by
  intro X₁ X₂ v e he hea
  have ho : IsTwoCartesian (schemeStackMap (pullback.fst g.left u)) (schemeOverStackMap v).left
      (schemeOverStackMap g).left (schemeStackMap u) := by
    rw [schemeOverStackMap_left, schemeOverStackMap_left]
    exact HodgeAtoms.isTwoCartesian_of_squareAt
      (HodgeAtoms.nonempty_twoCartesianSquareAt_schemeStackMap (IsPullback.of_hasPullback g.left u)).some
  obtain ⟨i⟩ := nonempty_iso_of_isTwoCartesian ho
  rw [← hea] at i
  obtain ⟨z, ⟨hb⟩, ⟨hr⟩⟩ := isTwoCartesian_lift_over_scheme (isTwoCartesian_swap hs)
    (V := pullback g.left u) (schemeStackMap (pullback.fst g.left u))
    ((schemeOverStackMap v).left.vcomp e.left)
    (i ≪≫ (Pseudofunctor.StrongTrans.associator (schemeOverStackMap v).left e.left a.left).symm)
  obtain ⟨z', hz⟩ := exists_over_hom r (schemeOverStackMap v) e z ⟨hr⟩
  refine ⟨z', ?_⟩
  rw [hz]
  have hc := isTwoCartesian_paste_cancel_scheme P.left (topL := z) (botL := e.left)
    (HodgeAtoms.hom_schemeStack_eq_of_iso hb).symm hea.symm (isTwoCartesian_swap hs) ho hr
  exact ⟨isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hc he, ⟨hb⟩, ⟨hr⟩⟩

/-- A class on the stack of a scheme over `P` has a cap with a bivariant class. -/
theorem IsBivariantCap.exists_cap {T T' : StackOver S₀} (hT : IsSeparatedDMFiniteType T)
    (hT' : IsSeparatedDMFiniteType T') {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom T' T}
    {b : StackOver.Hom T' (schemeOverStack W)} (hs : Sq(a,r,b)) (X : Over S₀)
    (e : StackOver.Hom (schemeOverStack X) T) (he : e.left.IsFiberwiseEquiv) {k l : ℤ} (hkl : k - p = l)
    (x : rationalChowGroup T.X k) : ∃ x' : rationalChowGroup T'.X l, IsBivariantCap g c a r b x x' := by
  obtain ⟨f, hf⟩ := exists_schemeOverStackMap cmp(e,a;(schemeOverStack X), (schemeOverStack P))
  have hf' : e.left.vcomp a.left = schemeStackMap f.left :=
    (congrArg Over.Hom.left hf).trans (schemeOverStackMap_left f)
  obtain ⟨Y, j, u, hj, d, hd, hda⟩ :
      ∃ (Y : Scheme.{0}) (j : Y ⟶ S₀) (u : Y ⟶ P.left), u ≫ P.hom = j ∧
        ∃ d : StackOver.Hom (schemeOverStack (Over.mk j)) T,
          d.left.IsFiberwiseEquiv ∧ d.left.vcomp a.left = schemeStackMap u :=
    ⟨X.left, X.hom, f.left, Over.w f, e, he, hf'⟩
  subst j
  let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
  let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  obtain ⟨di, hi, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d hd
  have h₁ := isSeparatedDMFiniteType_of_isFiberwiseEquiv di hi hT
  have : LocallyOfFiniteType (u ≫ P.hom) := locallyOfFiniteType_of_schemeOverStack h₁
  have := locallyOfFiniteType_of_comp u P.hom
  obtain ⟨d', hd', hb, hr⟩ := bivariantCapPullback hs Y u d hd hda
  obtain ⟨di', hi', _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv d' hd'
  have h₂ := isSeparatedDMFiniteType_of_isFiberwiseEquiv di' hi' hT'
  have : LocallyOfFiniteType X₁.hom := inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
  obtain ⟨y, hy⟩ := (chowProperPushforward_bijective_of_fiberwiseEquiv h₁ hT d hd k).2 x
  obtain ⟨z, hz⟩ := (schemeRationalChow X₁ k).surjective y
  refine ⟨_, (isBivariantCap_iff g c a r b x _).2 ⟨Y, u, inferInstance, hkl, d, d',
    h₁, h₂, hT, hT', (equiv_isProper_flat_pureDimensionZero h₁ hT d hd).1,
    (equiv_isProper_flat_pureDimensionZero h₂ hT' d' hd').1, z,
    hd, hd', ⟨eqToIso hda⟩, hb, hr, ?_, rfl⟩⟩
  rw [hz]
  exact hy

end HodgeAtoms.Stack
