module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank

import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.chow_pushforward_square_iso
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_scheme_cover
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.FiniteLocallyFreeFibreDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- For a flat proper morphism `q : B → Z` of separated finite-type Deligne–Mumford stacks over a
field `K` whose base change to every scheme is finite locally free of constant rank `d`, proper
pushforward after flat pullback along `q` equals multiplication by `d` on rational Chow groups. -/
theorem chowProperPushforward_flatPullback_of_finiteLocallyFree
    {K : Type u} [Field K]
    {B Z : StackOver (Spec (CommRingCat.of K))}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z)
    (hqProp : IsProperMorphismDMStacks hB hZ q)
    (hqFlat : IsFlatMorphismDMStacks q.left)
    (hqDim : IsPureRelativeDimensionDMStacks q.left 0)
    (d : ℕ)
    (hfin : ∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) Z.X),
      ∃ (V : Scheme.{u}) (g : V ⟶ U) (qV : StackInGroupoids.Hom (schemeStack V) B.X),
        Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d ∧
        IsTwoCartesian qV (HodgeAtoms.schemeStackMap g) q.left t)
    (k : ℤ) (a : rationalChowGroup Z.X k) :
    rationalChowReindex (X := Z.X) (Int.add_zero k)
      (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hB hZ q hqProp
        (rationalChowFlatPullback hB hZ q hqFlat 0 hqDim k a)) =
      (d : ℚ) • a := by
  classical
  -- Step 1: Take a finite surjective scheme cover `p : h_S → Z` and lift `a = p_* s`.
  have : IsNoetherian (Spec (CommRingCat.of K)) :=
    (AlgebraicGeometry.isNoetherian_Spec (R := CommRingCat.of K)).mpr inferInstance
  obtain ⟨S, p, hcover⟩ := integralDMStack_exists_finiteSchemeCover Z hZ.1 hZ.2.1 hZ.2.2
  have : IsSeparated S.hom := hcover.2.2.2.1
  have : LocallyOfFiniteType S.hom := hcover.2.2.2.2.1
  have : QuasiCompact S.hom := hcover.2.2.2.2.2.1
  have : IsLocallyNoetherian S.left := LocallyOfFiniteType.isLocallyNoetherian S.hom
  let SStack : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map S.hom))
  have hS : IsSeparatedDMFiniteType SStack := schemeStackOver_dm_ft S
  have hp : IsProperMorphismDMStacks hS hZ p := finiteSurjectiveCover_isProper hcover hS hZ
  obtain ⟨s, hs⟩ := chowProperPushforward_surjective_of_finiteSurjectiveCover hZ S p hcover hS hp k a
  -- Step 2: Base change `q` along `p` to a finite locally free scheme map `g : V → S` of rank `d`.
  obtain ⟨V, g, qV_raw, hrank, h2c⟩ := hfin S.left p.left
  let : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d := hrank
  have : IsFinite g := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank g d
  have : Flat g := Stacks.Morphisms.flat_of_isFiniteLocallyFreeOfRank g d
  have : IsProper g := Stacks.Morphisms.isProper_of_isFiniteLocallyFreeOfRank g d
  have : LocallyOfFiniteType g :=
    Stacks.Morphisms.locallyOfFiniteType_of_isFiniteLocallyFreeOfRank g d
  have : LocallyQuasiFinite g :=
    ((AlgebraicGeometry.IsFinite.iff_isProper_and_locallyQuasiFinite (f := g)).mp ‹IsFinite g›).2
  have : PureRelativeDimension 0 g :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_locallyQuasiFinite g
  let VOver : Over (Spec (CommRingCat.of K)) := Over.mk (g ≫ S.hom)
  let gOver : VOver ⟶ S := Over.homMk g rfl
  have : IsSeparated VOver.hom := MorphismProperty.comp_mem _ g S.hom inferInstance inferInstance
  have : LocallyOfFiniteType VOver.hom :=
    MorphismProperty.comp_mem _ g S.hom inferInstance inferInstance
  have : QuasiCompact VOver.hom :=
    MorphismProperty.comp_mem _ g S.hom inferInstance inferInstance
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian VOver.hom
  have : IsLocallyNoetherian VOver.left := ‹IsLocallyNoetherian V›
  let VStack : StackOver (Spec (CommRingCat.of K)) :=
    ⟨schemeStack VOver.left, HodgeAtoms.schemeStackMap VOver.hom⟩
  have hV : IsSeparatedDMFiniteType VStack := schemeStackOver_dm_ft VOver
  -- Promote `schemeStackMap g` and `qV_raw` to `StackOver.Hom`.
  have hgW : (HodgeAtoms.schemeStackMap g).vcomp SStack.toBase = VStack.toBase :=
    (schemeStackMap_comp_eq g S.hom).symm
  let gStack : StackOver.Hom VStack SStack := Over.homMk (HodgeAtoms.schemeStackMap g) hgW
  obtain ⟨cell⟩ := h2c.twoCell
  have hqVW : qV_raw.vcomp B.toBase = VStack.toBase := by
    have hq_w : q.left.vcomp Z.toBase = B.toBase := Over.w q
    have hp_w : (p.left : StackInGroupoids.Hom (schemeStack S.left) Z.X).vcomp Z.toBase =
        SStack.toBase := Over.w p
    have h1 : qV_raw.vcomp B.toBase = (qV_raw.vcomp q.left).vcomp Z.toBase := by
      rw [← hq_w]
      exact vcomp_assoc_schemeStack qV_raw q.left Z.toBase
    have h2 : ((HodgeAtoms.schemeStackMap g).vcomp p.left).vcomp Z.toBase = VStack.toBase :=
      (vcomp_assoc_schemeStack (HodgeAtoms.schemeStackMap g) p.left Z.toBase).symm.trans
        ((congrArg (fun m => (HodgeAtoms.schemeStackMap g).vcomp m) hp_w).trans hgW)
    rw [h1, ← h2]
    let f1 : (schemeStack V).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      qV_raw.vcomp q.left
    let f2 : (schemeStack V).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap g).vcomp p.left
    let cell' : f1 ≅ f2 := cell
    let zB : Z.X.toSchPseudofunctor ⟶ (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor :=
      Z.toBase
    exact HodgeAtoms.hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso cell' zB)
  let qV : StackOver.Hom VStack B := Over.homMk qV_raw hqVW
  -- Step 3: Flatness, pure relative dimension 0, and properness of the base-changed maps.
  have h2c' : IsTwoCartesian qV.left gStack.left q.left p.left := h2c
  have h2c_swap : IsTwoCartesian gStack.left qV.left p.left q.left := isTwoCartesian_swap h2c'
  have hgFlat : IsFlatMorphismDMStacks gStack.left := schemeStackMap_isFlatMorphismDMStacks
  have hgDim : IsPureRelativeDimensionDMStacks gStack.left 0 :=
    schemeStackMap_isPureRelativeDimensionDMStacks
  have hgProp : IsProperMorphismDMStacks hV hS gStack :=
    isProperMorphismDMStacks_of_isTwoCartesian hB hZ hV hS hqProp h2c'
  have hqVProp : IsProperMorphismDMStacks hV hB qV :=
    isProperMorphismDMStacks_of_isTwoCartesian hS hZ hV hB hp h2c_swap
  -- Step 4: Flat-proper base change and proper pushforward functoriality.
  have hbc :
      rationalChowFlatPullback hB hZ q hqFlat 0 hqDim k
          (chowProperPushforward K k hS hZ p hp s) =
        chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hB qV hqVProp
          (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s) :=
    LinearMap.congr_fun
      (chowProperPushforward_flatPullback_of_isTwoCartesian
        hS hZ hB hV p hp q hqFlat 0 hqDim gStack hgFlat hgDim qV hqVProp h2c_swap k) s
  have hsqPush :
      chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hB hZ q hqProp
          (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hB qV hqVProp
            (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)) =
        chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hS hZ p hp
          (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hS gStack hgProp
            (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)) :=
    LinearMap.congr_fun
      (chowProperPushforward_square_of_iso hV hB hS hZ qV q gStack p hqVProp hqProp hgProp hp
        ⟨cell⟩ (k + ((0 : ℕ) : ℤ)))
      (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)
  -- Step 5: Scheme-level push-pull on `TauCeti.ChowGroup S.left k` via Stacks 02RH.
  let : V.Over (Spec (.of K)) := ⟨VOver.hom⟩
  let : S.left.Over (Spec (.of K)) := ⟨S.hom⟩
  let : g.IsOver (Spec (.of K)) := ⟨Over.w gOver⟩
  have : LocallyOfFiniteType (V ↘ Spec (.of K)) := ‹LocallyOfFiniteType VOver.hom›
  have : LocallyOfFiniteType (S.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType S.hom›
  have : IsProper gOver.left := ‹IsProper g›
  have h0 : k + ((0 : ℕ) : ℤ) = k := Int.add_zero k
  have hSchemeTau :
      ∀ x : TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left k,
        Eq.mp (congrArg (TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left) h0)
          (HodgeAtoms.Chow.ChowGroup.map K g
            (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x)) = (d : ℤ) • x := by
    intro x
    apply (tauCeti_chowEquiv (S.left ↘ Spec (.of K)) k).injective
    rw [← HodgeAtoms.chowGroupCast_tauCeti_chowEquiv (k := K) (X := S.left) h0]
    have hMap :
        tauCeti_chowEquiv S.hom (k + ((0 : ℕ) : ℤ))
            (HodgeAtoms.Chow.ChowGroup.map K g
              (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x)) =
          Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) VOver.hom S.hom g
            (Over.w gOver) (k + ((0 : ℕ) : ℤ))
            (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
              (Stacks.Chow.fieldChowSituation K) VOver.hom S.hom g (Over.w gOver)
              (k + ((0 : ℕ) : ℤ)))
            (tauCeti_chowEquiv VOver.hom (k + ((0 : ℕ) : ℤ))
              (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x)) :=
      tauCeti_chowEquiv_map_proper gOver (k + ((0 : ℕ) : ℤ))
        (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x)
    change Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) S.hom h0
        (tauCeti_chowEquiv S.hom (k + ((0 : ℕ) : ℤ))
          (HodgeAtoms.Chow.ChowGroup.map K g
            (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x))) =
      tauCeti_chowEquiv S.hom k ((d : ℤ) • x)
    rw [hMap]
    have hFlat := tauCeti_chowEquiv_flatPullback (k := K) g 0 k x
    change Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation K) S.hom h0
        (Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) VOver.hom S.hom g
          (Over.w gOver) (k + ((0 : ℕ) : ℤ)) _
          (tauCeti_chowEquiv (V ↘ Spec (.of K)) (k + ((0 : ℕ) : ℤ))
            (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 x))) =
      tauCeti_chowEquiv S.hom k ((d : ℤ) • x)
    rw [hFlat]
    let C := Stacks.Chow.fieldChowSituation K
    obtain ⟨α, hα⟩ := QuotientAddGroup.mk'_surjective
      (Stacks.Chow.rationalEquivalences C S.hom k) (tauCeti_chowEquiv S.hom k x)
    have hrel_eq :
        stacksRelativeDimension_of_pureRelativeDimension g 0 =
          Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d :=
      Subsingleton.elim _ _
    have hbase_eq : CategoryTheory.comp_over g (Spec (.of K)) = Over.w gOver :=
      Subsingleton.elim _ _
    have hstep1 :
        Stacks.Chow.flatPullbackChowOfRelativeDimension C VOver.hom S.hom g
            (Over.w gOver) 0
            (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d) k
            (QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C S.hom k) α) =
          QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C VOver.hom (k + ((0 : ℕ) : ℤ)))
            (Stacks.Chow.flatPullback C VOver.hom S.hom g (Over.w gOver) 0
              (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d) k α) :=
      Stacks.Chow.flatPullbackChowOfRelativeDimension_mk C VOver.hom S.hom g (Over.w gOver) 0
        (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d) k α
    rw [map_zsmul]
    change Stacks.Chow.chowGroupCast C S.hom h0
        (Stacks.Chow.properChowPushforward C VOver.hom S.hom g (Over.w gOver)
          (k + ((0 : ℕ) : ℤ)) _
          (Stacks.Chow.flatPullbackChowOfRelativeDimension C VOver.hom S.hom g
            (Over.w gOver) 0
            (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d) k
            (tauCeti_chowEquiv S.hom k x))) =
      (d : ℤ) • tauCeti_chowEquiv S.hom k x
    rw [← hα, hstep1,
      Stacks.Chow.properChowPushforward_mk,
      Stacks.Chow.chowGroupCast_mk]
    have h02RH := Stacks.Chow.properPushforward_flatPullback_of_isFiniteLocallyFreeOfRank
      C VOver.hom S.hom g d (Over.w gOver) k h0 α
    have hinner :
        (h0 ▸
          Stacks.Chow.properPushforward C VOver.hom S.hom g (Over.w gOver) (k + ((0 : ℕ) : ℤ))
            (Stacks.Chow.flatPullback C VOver.hom S.hom g (Over.w gOver) 0
              (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank g d) k α) :
          Stacks.Chow.CycleGroup C S.hom k) = (d : ℤ) • α := h02RH
    rw [hinner, map_zsmul]
  -- Step 6: Lift scheme-level push-pull to `rationalChowGroup SStack.X k`.
  have hSchemeStack :
      rationalChowReindex (X := SStack.X) h0
        (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hS gStack hgProp
          (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)) =
        (d : ℚ) • s := by
    let eSk := (exists_addEquiv_chowGroup_schemeStack K S.left k).choose
    let eVk0 := (exists_addEquiv_chowGroup_schemeStack K V (k + ((0 : ℕ) : ℤ))).choose
    apply (eSk.toIntLinearEquiv.lTensor ℚ).injective
    have hReindexComp : ∀ {m n : ℤ} (h : m = n) (y : rationalChowGroup SStack.X m),
        LinearMap.lTensor ℚ
            (exists_addEquiv_chowGroup_schemeStack K S.left n).choose.toAddMonoidHom.toIntLinearMap
            (rationalChowReindex (X := SStack.X) h y) =
          LinearMap.lTensor ℚ
            (LinearEquiv.cast (R := ℤ)
              (M := TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left) h).toLinearMap
            (LinearMap.lTensor ℚ
              (exists_addEquiv_chowGroup_schemeStack K S.left m).choose.toAddMonoidHom.toIntLinearMap
              y) := by
      intro m n h y
      subst h
      rw [rationalChowReindex_rfl]
      change LinearMap.lTensor ℚ _ y =
        LinearMap.lTensor ℚ (LinearMap.id : TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left m →ₗ[ℤ] _) _
      rw [LinearMap.lTensor_id, LinearMap.id_apply]
      rfl
    have hcast_eq :
        (eSk.toIntLinearEquiv.lTensor ℚ)
          (rationalChowReindex (X := SStack.X) h0
            (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hS gStack hgProp
              (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s))) =
        LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack K S.left k).choose.toAddMonoidHom.toIntLinearMap
          (rationalChowReindex (X := SStack.X) h0
            (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hS gStack hgProp
              (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s))) := rfl
    rw [hcast_eq, hReindexComp h0]
    have hPush :
        LinearMap.lTensor ℚ
            (exists_addEquiv_chowGroup_schemeStack K S.left
              (k + ((0 : ℕ) : ℤ))).choose.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hV hS gStack hgProp
              (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)) =
          LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map K g).toIntLinearMap
            (LinearMap.lTensor ℚ eVk0.toAddMonoidHom.toIntLinearMap
              (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)) :=
      schemeStack_chowProperPushforward K VOver S gOver (k + ((0 : ℕ) : ℤ))
        hV hS gStack rfl hgProp
        (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s)
    rw [hPush]
    have hPullFun := rationalChowFlatPullback_scheme K g 0 k hV hS gStack
      (HodgeAtoms.schemeStackMap_def g) hgFlat hgDim
    have hPull :
        LinearMap.lTensor ℚ eVk0.toAddMonoidHom.toIntLinearMap
            (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s) =
          LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 (n := k)).toIntLinearMap
            (LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap s) := by
      have hVeq : eVk0.toIntLinearEquiv.toLinearMap = eVk0.toAddMonoidHom.toIntLinearMap := by
        ext y; rfl
      have hSeq : eSk.toIntLinearEquiv.toLinearMap = eSk.toAddMonoidHom.toIntLinearMap := by
        ext y; rfl
      have h1 := LinearMap.congr_fun hPullFun s
      change (LinearMap.baseChange ℚ eVk0.toIntLinearEquiv.toLinearMap)
          (rationalChowFlatPullback hV hS gStack hgFlat 0 hgDim k s) =
        (LinearMap.baseChange ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 (n := k)).toIntLinearMap)
          ((LinearMap.baseChange ℚ eSk.toIntLinearEquiv.toLinearMap) s) at h1
      rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor,
        LinearMap.baseChange_eq_lTensor, hVeq, hSeq] at h1
      exact h1
    rw [hPull]
    have hcomp :
        (((LinearEquiv.cast (R := ℤ)
              (M := TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left) h0).toLinearMap.comp
          (HodgeAtoms.Chow.ChowGroup.map K g (n := k + ((0 : ℕ) : ℤ))).toIntLinearMap).comp
            (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 (n := k)).toIntLinearMap) =
          (d : ℤ) • (LinearMap.id :
            TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left k →ₗ[ℤ] _) := by
      apply LinearMap.ext
      intro x
      exact hSchemeTau x
    have hL :
        LinearMap.lTensor ℚ
            (LinearEquiv.cast (R := ℤ)
              (M := TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left) h0).toLinearMap
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map K g).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback K g 0 (n := k)).toIntLinearMap
                (LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap s))) =
          LinearMap.lTensor ℚ
            ((d : ℤ) • (LinearMap.id :
              TauCeti.AlgebraicGeometry.Chow.ChowGroup S.left k →ₗ[ℤ] _))
            (LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap s) := by
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hcomp]
    rw [hL, LinearMap.lTensor_smul, LinearMap.smul_apply, LinearMap.lTensor_id, LinearMap.id_apply]
    change (d : ℤ) • (LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap s) =
      (LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap) ((d : ℚ) • s)
    have hsmul : (d : ℚ) • s = (d : ℤ) • s := by
      rw [← Int.cast_smul_eq_zsmul ℚ (d : ℤ)]
      norm_cast
    rw [hsmul]
    exact ((LinearMap.lTensor ℚ eSk.toAddMonoidHom.toIntLinearMap).map_smul (d : ℤ) s).symm
  -- Step 7: Push the scheme-level identity down along `p` to `Z`.
  rw [← hs, hbc, hsqPush, ← chowProperPushforward_reindex hS hZ p hp h0, hSchemeStack,
    map_smul]

end HodgeAtoms.Stack
