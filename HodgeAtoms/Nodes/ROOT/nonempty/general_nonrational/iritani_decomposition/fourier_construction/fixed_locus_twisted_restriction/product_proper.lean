module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

/-- The exterior product commutes with a proper pushforward on the first factor. -/
theorem bigJFixed_product_proper {K : Type} [Field K]
    {X X' Y P P' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (hP' : IsSeparatedDMFiniteType P')
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (x' : StackOver.Hom P' X') (y' : StackOver.Hom P' Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (prod' : IsTwoCartesian x'.left y'.left X'.toBase Y.toBase)
    (p : StackOver.Hom P' P) (q : StackOver.Hom X' X)
    (px : IsTwoCartesian x'.left p.left q.left x.left)
    (ey : (p.left ≫ y.left : P'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ y'.left)
    (hp : IsProperMorphismDMStacks hP' hP p) (hq : IsProperMorphismDMStacks hX' hX q)
    (a b : ℤ) (α : rationalChowGroup X'.X a) (β : rationalChowGroup Y.X b) :
    chowProperPushforward K (a+b) hP' hP p hp
      ((bigJFixed_chow_product hX' hY hP' x' y' prod' a b).exists.choose α β) =
    (bigJFixed_chow_product hX hY hP x y prod a b).exists.choose
      (chowProperPushforward K a hX' hX q hq α) β := by
  let F := (bigJFixed_chow_product hX hY hP x y prod a b).exists
  let G := (bigJFixed_chow_product hX' hY hP' x' y' prod' a b).exists
  let L := (chowProperPushforward K (a+b) hP' hP p hp).comp (G.choose α)
  let R := F.choose (chowProperPushforward K a hX' hX q hq α)
  suffices h : L = R from LinearMap.congr_fun h β
  apply rationalChowGroup_linearMap_ext hY b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
  let j := J.1.W.inclusionOver Y
  let s := StackOver.twoFibreProductFst y j
  let t := StackOver.twoFibreProductFst y' j
  let S := StackOver.twoFibreProduct y j
  let T := StackOver.twoFibreProduct y' j
  let f : StackOver.Hom S X := show S.toOver ⟶ X.toOver from s ≫ x
  let g : StackOver.Hom T X' := show T.toOver ⟶ X'.toOver from t ≫ x'
  obtain ⟨_, _, hS, hs, hf, df, _⟩ :=
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  obtain ⟨_, _, hT, ht, hg, dg, _⟩ :=
    bigJFixed_product_generator hY hP' y' x' (isTwoCartesian_swap prod') J.1 b J.2
  let k := StackOver.twoFibreProductBaseChange y' y j p ey
  have sq : IsTwoCartesian k.left t.left s.left p.left :=
    (StackOver.twoFibreProductBaseChange_isTwoCartesian y' y j p ey).1
  have hk := isProperMorphismDMStacks_of_isTwoCartesian hP' hP hT hS hp (isTwoCartesian_swap sq)
  have outer : IsTwoCartesian g.left k.left q.left f.left :=
    isTwoCartesian_paste_left px (isTwoCartesian_swap sq) rfl rfl
  have bc := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian
    hX' hX hS hT q hq f hf b.toNat df g hg dg k hk outer a) α
  have h₁ := LinearMap.congr_fun (F.choose_spec.2 J.1 J.2 hS hs hf df)
    (chowProperPushforward K a hX' hX q hq α)
  have h₂ := LinearMap.congr_fun (G.choose_spec.2 J.1 J.2 hT ht hg dg) α
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at h₁ h₂ bc
  dsimp only [L, R, LinearMap.comp_apply]
  rw [h₁, h₂, bc, rationalChowReindex_properPushforward]
  let w : StackOver.Hom T P := show T.toOver ⟶ P.toOver from t ≫ p
  have hw := dmStackProperComposition hT hP' hP t p ht hp
  have eq := (chowProperPushforward_comp_eq_of_iso hT hP' hP t p w ht hp hw
    ⟨Iso.refl _⟩ (a+b)).symm.trans
      (chowProperPushforward_comp_eq_of_iso hT hS hP k s w hk hs hw sq.twoCell (a+b))
  exact LinearMap.congr_fun eq _

end HodgeAtoms
