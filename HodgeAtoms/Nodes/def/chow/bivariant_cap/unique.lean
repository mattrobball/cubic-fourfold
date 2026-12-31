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


import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push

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

/-- Express a pushforward from one presentation by pushing through another. -/
theorem bivariantPresentationPush {X Y : Over S₀} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {T : StackOver S₀} {e : StackOver.Hom (schemeOverStack X) T}
    {d : StackOver.Hom (schemeOverStack Y) T}
    (q : X ⟶ Y) [IsProper q.left] (hq : (schemeOverStackMap q).left.IsFiberwiseEquiv)
    (h : Cell((schemeOverStack X),T;(schemeOverStackMap q).left.vcomp d.left,e.left))
    {hX : IsSeparatedDMFiniteType (schemeOverStack X)} {hY : IsSeparatedDMFiniteType (schemeOverStack Y)}
    {hT : IsSeparatedDMFiniteType T}
    (pe : IsProperMorphismDMStacks hX hT e) (pd : IsProperMorphismDMStacks hY hT d)
    (k : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ X.hom k) :
    chowProperPushforward ℂ k hX hT e pe (schemeRationalChow X k z) =
      chowProperPushforward ℂ k hY hT d pd (schemeRationalChow Y k
        ((Stacks.Chow.properChowPushforward C₀ X.hom Y.hom q.left (Over.w q) k
          (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ z)) := by
  have pq := (equiv_isProper_flat_pureDimensionZero hX hY (schemeOverStackMap q) hq).1
  rw [chowProperPushforward_comp_eq_of_iso hX hY hT (schemeOverStackMap q) d e pq pd pe h k,
    LinearMap.comp_apply, schemeRationalChow_push]

/-- The rational caps on two isomorphic test schemes agree under the induced
isomorphism of pullbacks, with arbitrary choices of the two structure maps. -/
theorem bivariantCapCompare {X Y : Scheme.{0}} (u : X ⟶ P.left) (v : Y ⟶ P.left)
    [LocallyOfFiniteType u] [LocallyOfFiniteType v]
    (q : X ⟶ Y) [IsIso q] (q' : pullback g.left u ⟶ pullback g.left v) [IsIso q']
    (ha : q ≫ v = u) (hb : q' ≫ pullback.fst g.left v = pullback.fst g.left u)
    (hr : q' ≫ pullback.snd g.left v = pullback.snd g.left u ≫ q)
    (k : ℤ) (z : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (u ≫ P.hom) k) :
    (Stacks.Chow.properChowPushforward C₀ (pullback.fst g.left u ≫ W.hom)
      (pullback.fst g.left v ≫ W.hom) q' (by rw [← Category.assoc, hb]) (k - p)
      (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
      ((c.cap u k).toIntLinearMap.baseChange ℚ z) =
    (c.cap v k).toIntLinearMap.baseChange ℚ
      ((Stacks.Chow.properChowPushforward C₀ (u ≫ P.hom) (v ≫ P.hom) q
        (by rw [← Category.assoc, ha]) k (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ z) := by
  subst u
  exact (rationalCap_proper (c := c) v q q' (IsPullback.of_vert_isIso ⟨hr.symm⟩) hb k z).symm

/-- The cap of a bivariant class with a class is unique. -/
theorem IsBivariantCap.unique {T T' : StackOver S₀} {a : StackOver.Hom T (schemeOverStack P)}
    {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)} (_ : Sq(a,r,b)) {k l : ℤ}
    {x : rationalChowGroup T.X k} {x₁ x₂ : rationalChowGroup T'.X l}
    (h₁ : IsBivariantCap g c a r b x x₁) (h₂ : IsBivariantCap g c a r b x x₂) : x₁ = x₂ := by
  obtain ⟨X, u, hu, h, e, e', hX, hX', hT, hT', pe, pe', z, he, he', ⟨ea⟩, ⟨eb⟩, er, ex, ex'⟩ :=
    (isBivariantCap_iff g c a r b x x₁).1 h₁
  obtain ⟨Y, v, hv, _, d, d', hY, hY', _, _, pd, pd', w, hd, hd', ⟨da⟩, ⟨db⟩, dr, dx, dx'⟩ :=
    (isBivariantCap_iff g c a r b x x₂).1 h₂
  obtain ⟨q, i, iq, hq, cq, ei, di⟩ := bivariantPresentationIso e d he hd
  obtain ⟨q', _, iq', hq', cq', _, _⟩ := bivariantPresentationIso e' d' he' hd'
  have ha := bivariantPresentationOver q cq a.left u v
    (HodgeAtoms.hom_schemeStack_eq_of_iso ea) (HodgeAtoms.hom_schemeStack_eq_of_iso da)
  have hb := bivariantPresentationOver q' cq' b.left (pullback.fst g.left u) (pullback.fst g.left v)
    (HodgeAtoms.hom_schemeStack_eq_of_iso eb) (HodgeAtoms.hom_schemeStack_eq_of_iso db)
  have hr := bivariantPresentationOver q' cq' (r.left.vcomp i.left)
    (pullback.snd g.left u ≫ q.left) (pullback.snd g.left v) (by
      rw [bivariantPresentationProjection _ r er i.left, ei, schemeStackMap_comp_eq]
      rfl
      ) (by
      rw [bivariantPresentationProjection _ r dr i.left, di]
      exact HodgeAtoms.hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.rightUnitor _))
  have := locallyOfFiniteType_of_schemeOverStack hX
  have := locallyOfFiniteType_of_schemeOverStack hY
  have := locallyOfFiniteType_of_schemeOverStack hX'
  have := locallyOfFiniteType_of_schemeOverStack hY'
  rw [bivariantPresentationPush q hq cq pe pd k z] at ex
  have hz := (schemeRationalChow (Over.mk (v ≫ P.hom)) k).injective
    ((chowProperPushforward_bijective_of_fiberwiseEquiv hY hT d hd k).1 (ex.trans dx.symm))
  rw [← ex', ← dx']
  rw [bivariantPresentationPush q' hq' cq' pe' pd' (k - p) _]
  apply congrArg (rationalChowReindex h)
  apply congrArg (chowProperPushforward ℂ (k - p) hY' hT' d' pd')
  apply congrArg (schemeRationalChow (Over.mk (pullback.fst g.left v ≫ W.hom)) (k - p))
  exact (bivariantCapCompare (c := c) u v q.left q'.left ha hb hr k z).trans
    (congrArg ((c.cap v k).toIntLinearMap.baseChange ℚ) hz)


end HodgeAtoms.Stack
