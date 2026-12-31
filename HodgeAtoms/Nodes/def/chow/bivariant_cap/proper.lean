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


import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_cancel
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_functoriality
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_compare
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_reflect
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_snd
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

/-- The cap with a bivariant class commutes with proper pushforward. -/
theorem IsBivariantCap.properPushforward {T T' Y Y' : StackOver S₀} (hT : IsSeparatedDMFiniteType T)
    (hT' : IsSeparatedDMFiniteType T') (hY : IsSeparatedDMFiniteType Y) (hY' : IsSeparatedDMFiniteType Y')
    {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)}
    {a₁ : StackOver.Hom Y (schemeOverStack P)} {r₁ : StackOver.Hom Y' Y} {b₁ : StackOver.Hom Y' (schemeOverStack W)}
    {k l : ℤ} {y : rationalChowGroup Y.X k} {y' : rationalChowGroup Y'.X l}
    (_ : IsBivariantCap g c a₁ r₁ b₁ y y') (_ : Sq(a,r,b)) (X : Over S₀)
    (e : StackOver.Hom (schemeOverStack X) T) (_ : e.left.IsFiberwiseEquiv)
    (f : StackOver.Hom Y T) (f' : StackOver.Hom Y' T')
    (_ : IsTwoCartesian f'.left r₁.left r.left f.left)
    (_ : Cell(Y,(schemeOverStack P);f.left.vcomp a.left,a₁.left))
    (_ : Cell(Y',(schemeOverStack W);f'.left.vcomp b.left,b₁.left))
    (hf : IsProperMorphismDMStacks hY hT f) (hf' : IsProperMorphismDMStacks hY' hT' f') :
    IsBivariantCap g c a r b (chowProperPushforward ℂ k hY hT f hf y)
      (chowProperPushforward ℂ l hY' hT' f' hf' y') := by
  rename_i hcapY sqT heT hcart hcY hcY'
  obtain ⟨Ysch, uY, huY, hdeg, eY, eY', hY₁, hY₂, -, -, heYp0, heY'p0, zY, heYeq, heY'eq,
    hce1, hce2, hce3, rfl, rfl⟩ := (isBivariantCap_iff g c a₁ r₁ b₁ y y').1 hcapY
  obtain ⟨fTP, hfTP⟩ := exists_schemeOverStackMap cmp(e,a;(schemeOverStack X),(schemeOverStack P))
  have hdaT0 : e.left.vcomp a.left = schemeStackMap fTP.left :=
    (congrArg Over.Hom.left hfTP).trans (schemeOverStackMap_left fTP)
  obtain ⟨j, uT, huTj, dT, hdT, hdaT⟩ :
      ∃ (j : X.left ⟶ S₀) (u : X.left ⟶ P.left), u ≫ P.hom = j ∧
        ∃ d : StackOver.Hom (schemeOverStack (Over.mk j)) T,
          d.left.IsFiberwiseEquiv ∧ d.left.vcomp a.left = schemeStackMap u :=
    ⟨X.hom, fTP.left, Over.w fTP, e, heT, hdaT0⟩
  subst j
  obtain ⟨eT', heT'eq, hceT'W, hceT'T⟩ := bivariantCapPullback sqT X.left uT dT hdT hdaT
  obtain ⟨diT, hiT, _, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv dT hdT
  obtain ⟨diT', hiT', _, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv eT' heT'eq
  have hX1T : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (uT ≫ P.hom))) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv diT hiT hT
  have hX2T : IsSeparatedDMFiniteType
      (schemeOverStack (Over.mk (pullback.fst g.left uT ≫ W.hom))) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv diT' hiT' hT'
  have hdTp := (equiv_isProper_flat_pureDimensionZero hX1T hT dT hdT).1
  have heT'p := (equiv_isProper_flat_pureDimensionZero hX2T hT' eT' heT'eq).1
  have heYp := (equiv_isProper_flat_pureDimensionZero hY₁ hY eY heYeq).1
  have heY'p := (equiv_isProper_flat_pureDimensionZero hY₂ hY' eY' heY'eq).1
  have : LocallyOfFiniteType (uT ≫ P.hom) := locallyOfFiniteType_of_schemeOverStack hX1T
  have huTlft : LocallyOfFiniteType uT := locallyOfFiniteType_of_comp uT P.hom
  have : LocallyOfFiniteType (Over.mk (uT ≫ P.hom) : Over S₀).hom :=
    inferInstanceAs (LocallyOfFiniteType (uT ≫ P.hom))
  have : LocallyOfFiniteType (Over.mk (pullback.fst g.left uT ≫ W.hom) : Over S₀).hom :=
    locallyOfFiniteType_of_schemeOverStack hX2T
  have : LocallyOfFiniteType (Over.mk (uY ≫ P.hom) : Over S₀).hom :=
    locallyOfFiniteType_of_schemeOverStack hY₁
  have : LocallyOfFiniteType (Over.mk (pullback.fst g.left uY ≫ W.hom) : Over S₀).hom :=
    locallyOfFiniteType_of_schemeOverStack hY₂
  obtain ⟨q, hcellq, _⟩ := bivariantPresentationMap eY heYeq dT hdT f
  obtain ⟨q', hcellq', _⟩ := bivariantPresentationMap eY' heY'eq eT' heT'eq f'
  have hcompY : IsProperMorphismDMStacks hY₁ hT
      cmp(eY,f;(schemeOverStack (Over.mk (uY ≫ P.hom))),T) :=
    dmStackProperComposition hY₁ hY hT eY f heYp hf
  have hcompY' : IsProperMorphismDMStacks hY₂ hT'
      cmp(eY',f';(schemeOverStack (Over.mk (pullback.fst g.left uY ≫ W.hom))),T') :=
    dmStackProperComposition hY₂ hY' hT' eY' f' heY'p hf'
  have hqstack : IsProperMorphismDMStacks hY₁ hX1T (schemeOverStackMap q) :=
    isProper_of_comp hY₁ hX1T hT (schemeOverStackMap q) dT
      cmp(eY,f;(schemeOverStack (Over.mk (uY ≫ P.hom))),T) hcellq hcompY
  have hq'stack : IsProperMorphismDMStacks hY₂ hX2T (schemeOverStackMap q') :=
    isProper_of_comp hY₂ hX2T hT' (schemeOverStackMap q') eT'
      cmp(eY',f';(schemeOverStack (Over.mk (pullback.fst g.left uY ≫ W.hom))),T') hcellq' hcompY'
  have : IsProper q.left := isProper_of_schemeOverStackMap q hqstack
  have : IsProper q'.left := isProper_of_schemeOverStackMap q' hq'stack
  have hu : (cmp(eY,f;(schemeOverStack (Over.mk (uY ≫ P.hom))),T)).left.vcomp a.left
      = schemeStackMap uY :=
    HodgeAtoms.hom_schemeStack_eq_of_iso ((Pseudofunctor.StrongTrans.associator eY.left f.left a.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) eY.left hcY.some ≪≫ hce1.some)
  have hqu : q.left ≫ uT = uY := bivariantPresentationOver (e := cmp(eY,f;(schemeOverStack (Over.mk (uY ≫ P.hom))),T)) q hcellq a.left uY uT hu hdaT
  have hu' : (cmp(eY',f';(schemeOverStack (Over.mk (pullback.fst g.left uY ≫ W.hom))),T')).left.vcomp
        b.left = schemeStackMap (pullback.fst g.left uY) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso ((Pseudofunctor.StrongTrans.associator eY'.left f'.left b.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) eY'.left hcY'.some ≪≫ hce2.some)
  have hv' : eT'.left.vcomp b.left = schemeStackMap (pullback.fst g.left uT) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso hceT'W.some
  have hq'u : q'.left ≫ pullback.fst g.left uT = pullback.fst g.left uY :=
    bivariantPresentationOver (e := cmp(eY',f';(schemeOverStack (Over.mk (pullback.fst g.left uY ≫ W.hom))),T')) q' hcellq' b.left _ _ hu' hv'
  have hq'snd : q'.left ≫ pullback.snd g.left uT
      = pullback.snd g.left uY ≫ q.left :=
    bivariantPresentationSnd _ _ q q' eY eY' dT eT' f f' r₁ r hdT hcart hce3 hceT'T hcellq hcellq'
  let zT := (Stacks.Chow.properChowPushforward C₀ (uY ≫ P.hom) (uT ≫ P.hom)
    q.left (Over.w q) k (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ zY
  have hcapq := bivariantCapProperCompare (c := c) uY uT q.left q'.left hqu hq'u hq'snd k zY
  refine (isBivariantCap_iff g c a r b _ _).2 ⟨X.left, uT, huTlft, hdeg, dT, eT',
    hX1T, hX2T, hT, hT', hdTp, heT'p, zT, hdT, heT'eq, ⟨eqToIso hdaT⟩, hceT'W, hceT'T, ?_, ?_⟩
  · -- dT push = f push y
    have hA1 : chowProperPushforward ℂ k hY₁ hX1T (schemeOverStackMap q) hqstack
          (schemeRationalChow (Over.mk (uY ≫ P.hom)) k zY)
        = schemeRationalChow (Over.mk (uT ≫ P.hom)) k zT := by
      exact schemeRationalChow_push _ _ q k hY₁ hX1T hqstack zY
    rw [← hA1]
    exact chowProperPushforward_comp_eq_of_cell hY₁ hX1T hT hY hqstack hdTp heYp hf hcellq k _
  · -- eT' push of cap = f' push y' (reindexed)
    have hB1 : schemeRationalChow (Over.mk (pullback.fst g.left uT ≫ W.hom)) (k - p)
          ((c.cap uT k).toIntLinearMap.baseChange ℚ zT)
        = chowProperPushforward ℂ (k - p) hY₂ hX2T (schemeOverStackMap q') hq'stack
          (schemeRationalChow (Over.mk (pullback.fst g.left uY ≫ W.hom)) (k - p)
            ((c.cap uY k).toIntLinearMap.baseChange ℚ zY)) := by
      rw [schemeRationalChow_push _ _ q' (k - p) hY₂ hX2T hq'stack _]
      exact congrArg (schemeRationalChow _ (k - p)) hcapq.symm
    rw [hB1,
      chowProperPushforward_comp_eq_of_cell hY₂ hX2T hT' hY' hq'stack heT'p heY'p hf' hcellq' (k - p) _]
    exact (chowProperPushforward_reindex hY' hT' f' hf' hdeg _).symm


end HodgeAtoms.Stack
