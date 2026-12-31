module

public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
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


import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push

import HodgeAtoms.Nodes.def.chow.bivariant_cap.unique
import HodgeAtoms.Nodes.def.chow.bivariant_cap.fundamental
import HodgeAtoms.Nodes.def.chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_point_free.stack_chart_tools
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

variable {T T' : StackOver S₀} {a : StackOver.Hom T (schemeOverStack P)}
    {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)}

/-- Over a monomorphic test, a presentation respecting the projection to the source
automatically respects the other projection. -/
theorem bivariantProjection_mono (sq : Sq(a,r,b)) {X Y : Over S₀}
    (e : StackOver.Hom (schemeOverStack X) T) (d : StackOver.Hom (schemeOverStack Y) T')
    (he : e.left.IsFiberwiseEquiv) (hd : d.left.IsFiberwiseEquiv)
    (u : X.left ⟶ P.left) [Mono u] (w : Y.left ⟶ W.left) (v : Y ⟶ X)
    (ha : e.left.vcomp a.left = schemeStackMap u)
    (hb : d.left.vcomp b.left = schemeStackMap w) (hv : w ≫ g.left = v.left ≫ u) :
    Cell((schemeOverStack Y),T;d.left.vcomp r.left,(schemeOverStackMap v).left.vcomp e.left) := by
  obtain ⟨q,⟨h⟩,_⟩ := bivariantPresentationMap d hd e he r
  have hu : (d.left.vcomp r.left).vcomp a.left = schemeStackMap (w ≫ g.left) := by
    rw [HodgeAtoms.hom_schemeStack_eq_of_iso (nonempty_vcomp_iso_of_isTwoCartesian sq d.left).some,
      hb, schemeOverStackMap_left, schemeStackMap_comp_eq]
  have eq : q = v := by
    apply Over.OverMorphism.ext
    apply (cancel_mono u).mp
    exact (bivariantPresentationOver (e := cmp(d,r;(schemeOverStack Y),T)) (d := e) q
      ⟨h⟩ a.left (w ≫ g.left) u hu ha).trans hv
  subst q
  exact ⟨h.symm⟩

/-- Compute a stack cap on a monomorphic scheme test by capping on the test scheme
and transporting across the chosen presentation of the pullback. -/
@[blueprint "HodgeAtoms.Stack.bivariantFundamental_eval"]
theorem bivariantFundamental_eval {k l : ℤ} {x : rationalChowGroup T.X k}
    {y : rationalChowGroup T'.X l} (h : IsBivariantCap g c a r b x y) (hl : k - p = l)
    {X : Scheme.{0}} (u : X ⟶ P.left) [LocallyOfFiniteType u] [Mono u]
    (e : StackOver.Hom (schemeOverStack (Over.mk (u ≫ P.hom))) T)
    (he : e.left.IsFiberwiseEquiv) (ha : e.left.vcomp a.left = schemeStackMap u)
    (hX : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (u ≫ P.hom))))
    (hT : IsSeparatedDMFiniteType T) (pe : IsProperMorphismDMStacks hX hT e)
    (hx : letI : LocallyOfFiniteType (Over.mk (u ≫ P.hom)).hom := inferInstanceAs (LocallyOfFiniteType (u ≫ P.hom))
          chowProperPushforward ℂ k hX hT e pe (schemeRationalChow (Over.mk (u ≫ P.hom)) k
      ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ (u ≫ P.hom) k)) = x)
    {D : Over S₀} [LocallyOfFiniteType D.hom]
    (d : StackOver.Hom (schemeOverStack D) T') (hd : d.left.IsFiberwiseEquiv)
    (hD : IsSeparatedDMFiniteType (schemeOverStack D)) (hT' : IsSeparatedDMFiniteType T')
    (pd : IsProperMorphismDMStacks hD hT' d)
    (j : pullback g.left u ⟶ D.left) [IsIso j] (hj : j ≫ D.hom = pullback.fst g.left u ≫ W.hom)
    (hb : (schemeStackMap j).vcomp (d.left.vcomp b.left) = schemeStackMap (pullback.fst g.left u)) :
    rationalChowReindex hl (chowProperPushforward ℂ (k-p) hD hT' d pd
      (schemeRationalChow D (k-p) ((1 : ℚ) ⊗ₜ[ℤ]
        Stacks.Chow.chowPushforwardOfIso C₀ _ D.hom j hj (k-p)
          (c.cap u k (Stacks.Chow.fundamentalChowClass C₀ _ k))))) = y := by
  let X₁ : Over S₀ := Over.mk (u ≫ P.hom)
  let X₂ : Over S₀ := Over.mk (pullback.fst g.left u ≫ W.hom)
  let v : X₂ ⟶ X₁ := Over.homMk (pullback.snd g.left u) (by
    change pullback.snd g.left u ≫ u ≫ P.hom = pullback.fst g.left u ≫ W.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w g])
  let t : X₂ ⟶ D := Over.homMk j hj
  have : IsIso t.left := inferInstanceAs (IsIso j)
  have : LocallyOfFiniteType X₂.hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left u ≫ W.hom))
  obtain ⟨h₂, ht, pt⟩ := bivariantCapIsoTest t hD
  let f := cmp((schemeOverStackMap t),d;(schemeOverStack X₂),T')
  have hf : f.left.IsFiberwiseEquiv := ht.comp hd
  have pf := (equiv_isProper_flat_pureDimensionZero h₂ hT' f hf).1
  have hfb : f.left.vcomp b.left = schemeStackMap (pullback.fst g.left u) := by
    change ((schemeOverStackMap t).left.vcomp d.left).vcomp b.left = _
    rw [← vcomp_assoc_schemeStack, schemeOverStackMap_left]
    exact hb
  have sq := h.cartesian
  refine IsBivariantCap.unique sq ?_ h
  refine (isBivariantCap_iff _ _ _ _ _ _ _).2
    ⟨X,u,inferInstance,hl,e,f,hX,h₂,hT,hT',pe,pf,
      (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C₀ _ k,he,hf,⟨eqToIso ha⟩,⟨eqToIso hfb⟩,
      bivariantProjection_mono sq e f he hf u _ v ha hfb pullback.condition,hx,?_⟩
  rw [bivariantPresentationPush t ht ⟨Iso.refl _⟩ pf pd, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap,
    Stacks.Chow.properChowPushforward_eq_chowPushforwardOfIso]
  rfl
end HodgeAtoms.Stack
