module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_to_base_proper
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open Opposite TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]
  (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
  (Y' : StackOver (Spec (CommRingCat.of K)))
  (hY' : IsDeligneMumford Y'.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
  (u : StackOver.Hom Y' Y)
  (hu : IsProperMorphismDMStacks hY' hY u)
  (F : StackFiniteLocallyFreeModule Y.X)
  {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)

include hu
/-- Every 2-Cartesian projective-bundle pullback morphism
`uP : P(u^*F) ⟶ P(F)` over a proper `u` is proper: it is the base change
of the proper morphism `u` along the proper projective-bundle projection
`p`, equivalently the cancellation of `p ≫ ·` against the proper
composite `p' ≫ u`. -/
@[blueprint "stackProjectiveBundle_pullbackMap_proper"]
theorem stackProjectiveBundle_pullbackMap_proper :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let hP' : IsDeligneMumford P'.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hY'.1 uF_et huF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY'.1 hY'.2.1 uF_et huF_et,
        stackProjectiveBundle_isFiniteType hY'.1 hY'.2.2 uF_et huF_et⟩
    ∀ (uP : StackOver.Hom P' P),
      IsTwoCartesian uP.left p'.left p.left u.left →
      IsProperMorphismDMStacks hP' hP uP := by
  intro uF huF F_et hF_et uF_et huF_et P p hP P' p' hP' uP hcart
  obtain ⟨cell, he⟩ := hcart.exists_lift_isEquivalence
  let L := lift.{u + 1, u} p.left u.left uP.left p'.left cell
  -- Compare the two pullbacks over the test scheme, preserving its projection.
  have htest (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) P.X) :
      ∃ e : @Homeomorph _ _
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack uP.left t))
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack u.left (t.vcomp p.left))),
        stackPointsMap (X := twoFibreProductStack uP.left t) (Y := schemeStack T)
          (snd.{u + 1, u} uP.left t) =
        stackPointsMap (X := twoFibreProductStack u.left (t.vcomp p.left)) (Y := schemeStack T)
          (snd.{u + 1, u} u.left (t.vcomp p.left)) ∘ e := by
    let X := twoFibreProductStack uP.left t
    let Z := twoFibreProductStack u.left (t.vcomp p.left)
    -- Put the test scheme first, replace the apex by the canonical pullback,
    -- paste the two squares and put the test scheme back in second position.
    let a := swap.{u + 1, u} uP.left t
    let triangle := (liftCompFst.{u + 1, u} p.left u.left uP.left p'.left cell).symm
    let b := mapRight.{u + 1, u} t L triangle
    let c := pullbackRightPullbackFst.{u + 1, u} p.left u.left t
    let d := swap.{u + 1, u} (t.vcomp p.left) u.left
    let φ : StackInGroupoids.Hom X Z := a ≫ b ≫ c ≫ d
    have hφ : ∀ U, (φ.app U).toFunctor.IsEquivalence := by
      intro U
      have hL : (L.app U).toFunctor.IsEquivalence := he U.as
      have hb : (b.app U).toFunctor.IsEquivalence :=
        isEquivalence_mapRight_app t L triangle U
      have ha : (a.app U).toFunctor.IsEquivalence := isEquivalence_swap_app uP.left t U
      have hc : (c.app U).toFunctor.IsEquivalence :=
        isEquivalence_pullbackRightPullbackFst_app p.left u.left t U
      have hd : (d.app U).toFunctor.IsEquivalence :=
        isEquivalence_swap_app (t.vcomp p.left) u.left U
      exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ ha
        (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hb
          (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hc hd))
    let E := φ.equivalenceOfIsEquivalence
    obtain ⟨e, heq⟩ := closedStackPointsEquivalenceHomeomorph (X := X) (Y := Z)
      φ E.inv ⟨E.unit.symm⟩ ⟨E.counit⟩
    refine ⟨e, ?_⟩
    rw [heq]
    symm
    apply stackPointsMap_comp_of_iso
    refine eqToIso (strongTrans_eq_of_pt (P := yoneda.obj T) ?_)
    intro S x
    exact hom_eq (yoneda.obj T)
      (((mapRightCompFst t L triangle).hom.as.app ⟨op S⟩).toNatTrans.app
        ((a.app ⟨op S⟩).toFunctor.obj x))
  have hu' := (IsProperMorphismDMStacks.iff_stackPointsMap hY' hY u).mp hu
  apply (IsProperMorphismDMStacks.iff_stackPointsMap hP' hP uP).mpr
  dsimp only at hu' ⊢
  let pointsTopology (W : StackInGroupoids.{u}) : TopologicalSpace (dmFiniteTypeProperStacks.points W) :=
    dmFiniteTypeProperStacks.pointsTopology W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T t V ho hc
    obtain ⟨e, heq⟩ := htest T t
    have h := hu'.1 T (t.vcomp p.left) V ho hc
    rw [heq, Set.preimage_comp]
    exact e.isCompact_preimage.mpr h
  · -- The atlas criterion applies over the affine base and again over T.
    have hft := ((finite_type_atlas_criterion P' hP'.1.isAlgebraicStack).2
      inferInstance inferInstance).mp hP'.2.2
    intro T t A
    have hZ := stackBaseChange_locallyOfFiniteType uP hft.1 hP.1.isAlgebraicStack t
    have hAlg := twoFibreProduct_isAlgebraicStack uP.left t hP'.1.isAlgebraicStack
      hP.1.isAlgebraicStack (schemeStack_isDeligneMumford T).isAlgebraicStack
    have hAll := (finite_type_atlas_criterion _ hAlg).1.mpr hZ A
    let φ := homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
      (A.map.vcomp (snd.{u + 1, u} uP.left t))
    have hφ : yoneda.preimage φ = φ.app (op A.U) (𝟙 A.U) := by
      have h := congrFun (congrArg (fun η => (η.app (op A.U) : _ → _))
        (yoneda.map_preimage φ)) (𝟙 A.U)
      exact (Category.id_comp (yoneda.preimage φ)).symm.trans h
    rw [hφ]
    exact hAll
  · -- The tested relative diagonal is closed in a proper isomorphism space.
    obtain ⟨δ, eA, eB, hcompat⟩ :=
      (twoFibreProduct_universal.{u, u + 1} uP.left uP.left P'.X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _)
    have hcomm := (Category.comp_id _).symm.trans hcompat
    refine ⟨δ, eA, eB, hcomm, (IsProperStack.iff_representable δ).mpr
      ((isRepresentableWith_iff δ).mpr ⟨P'.X.isGroupoid,
      twoFibreProduct_isGroupoid.{u, u + 1} uP.left uP.left P'.X.isGroupoid P'.X.isGroupoid, ?_⟩)⟩
    intro T t
    obtain ⟨R, S, i, hS, hi, hq⟩ := relativeDiagonalTest_closedIn_sourceIsom.{u}
      hP'.1.isAlgebraicStack hP.2.1 uP δ eA eB hcomm T t
    let c := (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    have hbase : P'.str c.fst = P'.str c.snd := by
      rw [← uP.str_app T c.fst, ← uP.str_app T c.snd]
      exact hom_eq (yoneda.obj _) ((P.toBase.app (.mk (op T))).toFunctor.map c.iso.hom)
    refine ⟨R, hq ▸ ?_⟩
    exact isProperHom_comp_closedImmersion i S.isomToBase R.isAlgebraicSpace hS hi
      (stackProjectiveBundle_isomToBase_isProper hY'.1 hY'.2.1 uF_et huF_et T _ _ hbase S)
  · intro T t
    obtain ⟨e, heq⟩ := htest T t
    have h := hu'.2.2.2 T (t.vcomp p.left)
    rw [heq]
    exact h.comp e.isClosedMap

end HodgeAtoms.Stack
