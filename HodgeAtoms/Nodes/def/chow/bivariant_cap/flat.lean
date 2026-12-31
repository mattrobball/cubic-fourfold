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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

import HodgeAtoms.Nodes.«def».chow.bivariant_cap.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.exists
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.presentation_snd
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.flat_compare
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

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

/-- The cap with a bivariant class commutes with flat pullback. -/
theorem IsBivariantCap.flatPullback {T T' Y Y' : StackOver S₀} (hT : IsSeparatedDMFiniteType T)
    (hT' : IsSeparatedDMFiniteType T') (hY : IsSeparatedDMFiniteType Y) (hY' : IsSeparatedDMFiniteType Y')
    {a : StackOver.Hom T (schemeOverStack P)} {r : StackOver.Hom T' T} {b : StackOver.Hom T' (schemeOverStack W)}
    {a₁ : StackOver.Hom Y (schemeOverStack P)} {r₁ : StackOver.Hom Y' Y} {b₁ : StackOver.Hom Y' (schemeOverStack W)}
    {k l : ℤ} {x : rationalChowGroup T.X k} {x' : rationalChowGroup T'.X l}
    (_ : IsBivariantCap g c a r b x x') (X : Over S₀) (e : StackOver.Hom (schemeOverStack X) Y)
    (_ : e.left.IsFiberwiseEquiv) (f : StackOver.Hom Y T) (f' : StackOver.Hom Y' T')
    (_ : IsTwoCartesian f'.left r₁.left r.left f.left)
    (_ : Cell(Y,(schemeOverStack P);f.left.vcomp a.left,a₁.left))
    (_ : Cell(Y',(schemeOverStack W);f'.left.vcomp b.left,b₁.left))
    (hf : IsFlatMorphismDMStacks f.left) (hf' : IsFlatMorphismDMStacks f'.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks f.left n) (hn' : IsPureRelativeDimensionDMStacks f'.left n) :
    IsBivariantCap g c a₁ r₁ b₁ (rationalChowFlatPullback hY hT f hf n hn k x)
      (rationalChowFlatPullback hY' hT' f' hf' n hn' l x') := by
  rename_i hcapT heX hcart hcY hcY'
  have sqY := isTwoCartesian_paste_top (isTwoCartesian_swap hcart) hcapT.cartesian
  rw [HodgeAtoms.hom_schemeStack_eq_of_iso hcY.some,
    HodgeAtoms.hom_schemeStack_eq_of_iso hcY'.some] at sqY
  obtain ⟨Tsch, uT, huT, hdeg, dT, eT', hX1T, hX2T, -, -, hdTp, heT'p, zT, hdT, heT'eq,
    ⟨da⟩, hceT'W, hceT'T, rfl, rfl⟩ := (isBivariantCap_iff g c a r b x x').1 hcapT
  subst l
  rw [rationalChowReindex_rfl]
  have hdaT := HodgeAtoms.hom_schemeStack_eq_of_iso da
  obtain ⟨fYP, hfYP⟩ := exists_schemeOverStackMap cmp(e,a₁;(schemeOverStack X),(schemeOverStack P))
  have hdaY0 : e.left.vcomp a₁.left = schemeStackMap fYP.left :=
    (congrArg Over.Hom.left hfYP).trans (schemeOverStackMap_left fYP)
  obtain ⟨j, uY, huYj, eY, heYeq, hdaY⟩ :
      ∃ (j : X.left ⟶ S₀) (u : X.left ⟶ P.left), u ≫ P.hom = j ∧
        ∃ d : StackOver.Hom (schemeOverStack (Over.mk j)) Y,
          d.left.IsFiberwiseEquiv ∧ d.left.vcomp a₁.left = schemeStackMap u :=
    ⟨X.hom, fYP.left, Over.w fYP, e, heX, hdaY0⟩
  subst j
  obtain ⟨eY', heY'eq, hce2, hce3⟩ := bivariantCapPullback sqY X.left uY eY heYeq hdaY
  obtain ⟨diY, hiY, _, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv eY heYeq
  obtain ⟨diY', hiY', _, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv eY' heY'eq
  have hY₁ : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (uY ≫ P.hom))) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv diY hiY hY
  have hY₂ : IsSeparatedDMFiniteType
      (schemeOverStack (Over.mk (pullback.fst g.left uY ≫ W.hom))) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv diY' hiY' hY'
  have heYp := (equiv_isProper_flat_pureDimensionZero hY₁ hY eY heYeq).1
  have heY'p := (equiv_isProper_flat_pureDimensionZero hY₂ hY' eY' heY'eq).1
  have : LocallyOfFiniteType (uY ≫ P.hom) := locallyOfFiniteType_of_schemeOverStack hY₁
  have huYlft : LocallyOfFiniteType uY := locallyOfFiniteType_of_comp uY P.hom
  have : LocallyOfFiniteType (Over.mk (uY ≫ P.hom) : Over S₀).hom :=
    inferInstanceAs (LocallyOfFiniteType (uY ≫ P.hom))
  have : LocallyOfFiniteType (Over.mk (pullback.fst g.left uY ≫ W.hom) : Over S₀).hom :=
    locallyOfFiniteType_of_schemeOverStack hY₂
  have := locallyOfFiniteType_of_schemeOverStack hX1T
  have := locallyOfFiniteType_of_schemeOverStack hX2T
  obtain ⟨q, hcellq, sq⟩ := bivariantPresentationMap eY heYeq dT hdT f
  obtain ⟨q', hcellq', sq'⟩ := bivariantPresentationMap eY' heY'eq eT' heT'eq f'
  have hu : (cmp(eY,f;(schemeOverStack (Over.mk (uY ≫ P.hom))),T)).left.vcomp a.left
      = schemeStackMap uY :=
    HodgeAtoms.hom_schemeStack_eq_of_iso ((Pseudofunctor.StrongTrans.associator eY.left f.left a.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) eY.left hcY.some ≪≫ eqToIso hdaY)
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
  have : LocallyOfFiniteType q.left := by
    have : LocallyOfFiniteType (q.left ≫ uT) := hqu.symm ▸ huYlft
    exact locallyOfFiniteType_of_comp q.left uT
  have : LocallyOfFiniteType q'.left := by
    have : LocallyOfFiniteType (q'.left ≫ pullback.fst g.left uT) := by rw [hq'u]; infer_instance
    exact locallyOfFiniteType_of_comp q'.left (pullback.fst g.left uT)
  obtain ⟨fq, pq⟩ := bivariantPresentationFlat hY hT heYeq hdT f hf n hn q sq
  obtain ⟨fq', pq'⟩ := bivariantPresentationFlat hY' hT' heY'eq heT'eq f' hf' n hn' q' sq'
  have fqS : IsFlatMorphismDMStacks (schemeOverStackMap q).left := by
    rw [schemeOverStackMap_left]; exact schemeStackMap_isFlatMorphismDMStacks
  have pqS : IsPureRelativeDimensionDMStacks (schemeOverStackMap q).left n := by
    rw [schemeOverStackMap_left]; exact schemeStackMap_isPureRelativeDimensionDMStacks
  have fqS' : IsFlatMorphismDMStacks (schemeOverStackMap q').left := by
    rw [schemeOverStackMap_left]; exact schemeStackMap_isFlatMorphismDMStacks
  have pqS' : IsPureRelativeDimensionDMStacks (schemeOverStackMap q').left n := by
    rw [schemeOverStackMap_left]; exact schemeStackMap_isPureRelativeDimensionDMStacks
  have h : k + (n : ℤ) - p = k - p + n := by omega
  let zY := (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ (uY ≫ P.hom) (uT ≫ P.hom)
    q.left (Over.w q) n (stacksRelativeDimension_of_pureRelativeDimension q.left n) k).toIntLinearMap.baseChange ℚ zT
  refine (isBivariantCap_iff g c a₁ r₁ b₁ _ _).2 ⟨X.left, uY, huYlft, h, eY, eY',
    hY₁, hY₂, hY, hY', heYp, heY'p, zY, heYeq, heY'eq, ⟨eqToIso hdaY⟩, hce2, hce3, ?_, ?_⟩
  · have heq := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
      hX1T hT hY hY₁ dT hdTp f hf n hn (schemeOverStackMap q) fqS pqS eY heYp
      (isTwoCartesian_swap sq) k) (schemeRationalChow (Over.mk (uT ≫ P.hom)) k zT)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, schemeRationalChow_flat] at heq
    exact heq.symm
  · have heq := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
      hX2T hT' hY' hY₂ eT' heT'p f' hf' n hn' (schemeOverStackMap q') fqS' pqS' eY' heY'p
      (isTwoCartesian_swap sq') (k - p))
      (schemeRationalChow (Over.mk (pullback.fst g.left uT ≫ W.hom)) (k - p) ((c.cap uT k).toIntLinearMap.baseChange ℚ zT))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, schemeRationalChow_flat] at heq
    rw [← chowProperPushforward_reindex]
    exact (congrArg (chowProperPushforward ℂ (k - p + n) hY₂ hY' eY' heY'p)
      (bivariantFlatComparison (c := c) uY uT q.left q'.left hqu hq'u hq'snd n k zT h)).trans heq.symm


end HodgeAtoms.Stack
