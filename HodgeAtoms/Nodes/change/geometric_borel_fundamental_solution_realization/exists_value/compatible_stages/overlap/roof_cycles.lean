module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Two classes with the same pullback to a common cartesian cover have proper pushforwards to two
schemes with the same pullback to the common scheme roof. -/
theorem flatPullback_pushforward_eq_of_roof (P P' R : Over S)
    [IsLocallyNoetherian P.left] [LocallyOfFiniteType (P.left ↘ S)]
    [IsLocallyNoetherian P'.left] [LocallyOfFiniteType (P'.left ↘ S)]
    [IsLocallyNoetherian R.left] [LocallyOfFiniteType (R.left ↘ S)]
    (p : R ⟶ P) (p' : R ⟶ P') (e e' : ℕ) [p.left.IsOver S] [p'.left.IsOver S] [Flat p.left] [Flat p'.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e p.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e' p'.left]
    {M M' C : StackOver S} (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (hC : IsSeparatedDMFiniteType C) (hP : IsSeparatedDMFiniteType (Rep P))
    (hP' : IsSeparatedDMFiniteType (Rep P')) (hR : IsSeparatedDMFiniteType (Rep R))
    (ev : StackOver.Hom M (Rep P)) (hev : IsProperMorphismDMStacks hM hP ev)
    (ev' : StackOver.Hom M' (Rep P')) (hev' : IsProperMorphismDMStacks hM' hP' ev')
    (f : StackOver.Hom C M) (hf : IsFlatMorphismDMStacks f.left) (hfd : IsPureRelativeDimensionDMStacks f.left e)
    (f' : StackOver.Hom C M') (hf' : IsFlatMorphismDMStacks f'.left)
    (hfd' : IsPureRelativeDimensionDMStacks f'.left e') (w : StackOver.Hom C (Rep R))
    (sq : IsTwoCartesian f.left w.left ev.left (schemeStackMap p.left))
    (sq' : IsTwoCartesian f'.left w.left ev'.left (schemeStackMap p'.left))
    (k k' : ℤ) (x : rationalChowGroup M.X k) (x' : rationalChowGroup M'.X k') (h : k' + e' = k + e)
    (hx : rationalChowReindex h (rationalChowFlatPullback hC hM' f' hf' e' hfd' k' x') =
      rationalChowFlatPullback hC hM f hf e hfd k x) :
    h ▸ (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k')).toIntLinearMap.baseChange ℚ
        (((exists_addEquiv_chowGroup_schemeStack ℂ P'.left k').choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ k' hM' hP' ev' hev' x')) =
      (Chow.ChowGroup.flatPullback ℂ p.left e (n := k)).toIntLinearMap.baseChange ℚ
        (((exists_addEquiv_chowGroup_schemeStack ℂ P.left k).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ k hM hP ev hev x)) := by
  -- Properness of `p.left` and `p'.left` follows from the hypotheses over `S`.
  haveI hcompft : LocallyOfFiniteType (p.left ≫ P.hom) := by
    rw [Over.w p]; exact ‹LocallyOfFiniteType (R.left ↘ S)›
  have hpft : LocallyOfFiniteType p.left := locallyOfFiniteType_of_comp p.left P.hom
  haveI hcompft' : LocallyOfFiniteType (p'.left ≫ P'.hom) := by
    rw [Over.w p']; exact ‹LocallyOfFiniteType (R.left ↘ S)›
  have hpft' : LocallyOfFiniteType p'.left := locallyOfFiniteType_of_comp p'.left P'.hom
  haveI := hpft
  haveI := hpft'
  -- The induced maps between the "representable" stacks `Rep R`, `Rep P`, `Rep P'`.
  have wtri : (schemeStackMap p.left).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.hom)) =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map R.hom) := by
    rw [show HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.hom) = schemeStackMap P.hom from rfl,
      show HodgeAtoms.Stack.ofPresheafHom (yoneda.map R.hom) = schemeStackMap R.hom from rfl,
      ← schemeStackMap_comp_eq, Over.w p]
  have wtri' : (schemeStackMap p'.left).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.hom)) =
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map R.hom) := by
    rw [show HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.hom) = schemeStackMap P'.hom from rfl,
      show HodgeAtoms.Stack.ofPresheafHom (yoneda.map R.hom) = schemeStackMap R.hom from rfl,
      ← schemeStackMap_comp_eq, Over.w p']
  let gP : StackOver.Hom (Rep R) (Rep P) := Over.homMk (schemeStackMap p.left) wtri
  let gP' : StackOver.Hom (Rep R) (Rep P') := Over.homMk (schemeStackMap p'.left) wtri'
  have hgP : IsFlatMorphismDMStacks (schemeStackMap p.left) :=
    schemeStackMap_isFlatMorphismDMStacks (φ := p.left)
  have hgP' : IsFlatMorphismDMStacks (schemeStackMap p'.left) :=
    schemeStackMap_isFlatMorphismDMStacks (φ := p'.left)
  have hgPn : IsPureRelativeDimensionDMStacks (schemeStackMap p.left) e :=
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := p.left)
  have hgP'n : IsPureRelativeDimensionDMStacks (schemeStackMap p'.left) e' :=
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := p'.left)
  have hsq : IsTwoCartesian f.left w.left ev.left gP.left := sq
  have hsq' : IsTwoCartesian f'.left w.left ev'.left gP'.left := sq'
  -- The common map `w` is proper by base change.
  have hw : IsProperMorphismDMStacks hC hR w :=
    isProperMorphismDMStacks_of_isTwoCartesian hM hP hC hR hev hsq
  have hw' : IsProperMorphismDMStacks hC hR w :=
    isProperMorphismDMStacks_of_isTwoCartesian hM' hP' hC hR hev' hsq'
  -- Flat proper base change in the two cartesian squares.
  have hbase₁ := chowProperPushforward_flatPullback_of_isTwoCartesian hM hP hR hC ev hev gP hgP
    e hgPn f hf hfd w hw hsq k
  have hbase₂ := chowProperPushforward_flatPullback_of_isTwoCartesian hM' hP' hR hC ev' hev' gP' hgP'
    e' hgP'n f' hf' hfd' w hw' hsq' k'
  have h1 := LinearMap.congr_fun hbase₁ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  have h2 := LinearMap.congr_fun hbase₂ x'
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  -- The two pushforwards agree after transporting back along `h`.
  have HT : rationalChowFlatPullback hR hP gP hgP e hgPn k
        (chowProperPushforward ℂ k hM hP ev hev x) =
      rationalChowReindex h
        (rationalChowFlatPullback hR hP' gP' hgP' e' hgP'n k'
          (chowProperPushforward ℂ k' hM' hP' ev' hev' x')) := by
    rw [h1, h2, ← chowProperPushforward_reindex hC hR w hw' h
      (rationalChowFlatPullback hC hM' f' hf' e' hfd' k' x'), hx]
  -- The scheme-stack comparison maps.
  have hA (U : Scheme) [U.Over S] [LocallyOfFiniteType (U ↘ S)] [IsLocallyNoetherian U] (n : ℤ)
      (y : ℚ ⊗[ℤ] ChowGroup (schemeStack U) n) :
      (exists_addEquiv_chowGroup_schemeStack ℂ U n).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ y =
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ U n).toIntLinearMap y := by
    have hXeq : (exists_addEquiv_chowGroup_schemeStack ℂ U n).choose.toIntLinearEquiv.toLinearMap =
        (exists_addEquiv_chowGroup_schemeStack ℂ U n).choose.toAddMonoidHom.toIntLinearMap := by
      ext z
      rfl
    rw [hXeq, chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ U n, LinearMap.baseChange_eq_lTensor]
  have hcomp₁ := chowGroupSchemeStackHom_flatPullback ℂ p'.left e' k' hR hP' gP'
    (show gP'.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map p'.left) from rfl) hgP' hgP'n
    (chowProperPushforward ℂ k' hM' hP' ev' hev' x')
  have hcomp₂ := chowGroupSchemeStackHom_flatPullback ℂ p.left e k hR hP gP
    (show gP.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map p.left) from rfl) hgP hgPn
    (chowProperPushforward ℂ k hM hP ev hev x)
  have hcast3 {a b : ℤ} (hab : a = b) (z : rationalChowGroup (schemeStack R.left) a) :
      hab ▸ (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ R.left a).toIntLinearMap z) =
        LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ R.left b).toIntLinearMap
          (rationalChowReindex hab z) := by
    subst hab
    simp [rationalChowReindex_rfl]
  rw [hA P'.left k' (chowProperPushforward ℂ k' hM' hP' ev' hev' x'),
    hA P.left k (chowProperPushforward ℂ k hM hP ev hev x)]
  simp only [LinearMap.baseChange_eq_lTensor]
  rw [← hcomp₁, ← hcomp₂, HT]
  exact hcast3 h (rationalChowFlatPullback hR hP' gP' hgP' e' hgP'n k'
    (chowProperPushforward ℂ k' hM' hP' ev' hev' x'))

end HodgeAtoms.Stack

