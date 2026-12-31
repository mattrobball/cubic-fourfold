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


import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap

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

open TauCeti.AlgebraicGeometry.Spaces

/-- A Cartesian comparison along two scheme presentations detects flatness
and pure relative dimension on the representing scheme map. -/
theorem bivariantPresentationFlat {A B : Over S₀} {Y T : StackOver S₀}
    (hY : IsSeparatedDMFiniteType Y) (hT : IsSeparatedDMFiniteType T)
    {e : StackOver.Hom (schemeOverStack A) Y} (he : e.left.IsFiberwiseEquiv)
    {d : StackOver.Hom (schemeOverStack B) T} (hd : d.left.IsFiberwiseEquiv)
    (f : StackOver.Hom Y T) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n) (q : A ⟶ B)
    (hs : IsTwoCartesian e.left (schemeOverStackMap q).left f.left d.left) :
    Flat q.left ∧ PureRelativeDimension n q.left := by
  rw [schemeOverStackMap_left] at hs
  obtain ⟨cell, hc⟩ := hs.exists_lift_isEquivalence
  refine ⟨HodgeAtoms.flat_of_isFlatMorphismDMStacks_chart hY.1 hT.1 f.left hf e.left d.left
    (isRepresentableEtale_of_isFiberwiseEquiv e.left he)
    (isRepresentableEtale_of_isFiberwiseEquiv d.left hd) q.left cell, ?_⟩
  let L : StackInGroupoids.Hom (schemeStack A.left) (twoFibreProductStack f.left d.left) :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} f.left d.left e.left (schemeStackMap q.left) cell
  have hL : L.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun V => hc (op V)
  have hsurj : IsRepresentableWith (HoldsViaSome @Surjective) L := by
    refine IsRepresentableWith.of_fiberwiseEquiv L hL _ fun V => ?_
    refine (holdsViaSome_iff_exists _).mpr ⟨⟨V, 𝟙 (yoneda.obj V), EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj V) ≫ 𝟙 (yoneda.obj V)) = 𝟙 V := by simp
    rw [hid]
    exact inferInstanceAs (Surjective (𝟙 V))
  have H := (hn B.left d.left).2 A.left L (isRepresentableEtale_of_isFiberwiseEquiv L hL) hsurj
  have hl : L.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} f.left d.left) =
      schemeStackMap q.left :=
    HodgeAtoms.hom_schemeStack_eq_of_iso (TauCeti.Stack.twoFiberProduct.liftCompSnd f.left d.left e.left (schemeStackMap q.left) cell)
  rw [hl, preimage_homOfStrongTrans_schemeStackMap] at H
  exact H

/-- Flat pullback on scheme stacks corresponds to the rational extension
of flat pullback on schemes. -/
theorem schemeRationalChow_flat
    {U V : Over S₀} [LocallyOfFiniteType U.hom] [LocallyOfFiniteType V.hom]
    (φOver : U ⟶ V) [LocallyOfFiniteType φOver.left] [Flat φOver.left]
    (n : ℕ) [PureRelativeDimension n φOver.left]
    (hU : IsSeparatedDMFiniteType (schemeOverStack U))
    (hV : IsSeparatedDMFiniteType (schemeOverStack V))
    (hg : IsFlatMorphismDMStacks (schemeOverStackMap φOver).left)
    (hd : IsPureRelativeDimensionDMStacks (schemeOverStackMap φOver).left n)
    (j : ℤ) (w : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ V.hom j) :
    rationalChowFlatPullback hU hV (schemeOverStackMap φOver) hg n hd j
        (schemeRationalChow V j w)
      = schemeRationalChow U (j + (n : ℤ))
          ((Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ U.hom V.hom φOver.left
              (Over.w φOver) n
              (stacksRelativeDimension_of_pureRelativeDimension φOver.left n) j).toIntLinearMap.baseChange ℚ w) := by
  let : U.left.Over S₀ := ⟨U.hom⟩
  let : V.left.Over S₀ := ⟨V.hom⟩
  have : LocallyOfFiniteType (U.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType U.hom)
  have : LocallyOfFiniteType (V.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType V.hom)
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  apply (schemeRationalChow U (j + (n : ℤ))).symm.injective
  rw [LinearEquiv.symm_apply_apply, schemeRationalChow_symm_apply]
  have h := HodgeAtoms.trrScheme_flat U V φOver n
    (stacksRelativeDimension_of_pureRelativeDimension φOver.left n) j _ rfl hU hV
    (schemeOverStackMap φOver) (schemeOverStackMap_left φOver) hg hd (schemeRationalChow V j w)
  rw [rationalChowReindex_rfl] at h
  exact h.trans (congrArg _ ((schemeRationalChow_symm_apply V j _).symm.trans
    ((schemeRationalChow V j).symm_apply_apply w)))

end HodgeAtoms.Stack
