module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_dimension_any_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank

/-! # Dimension of an algebraic space at a point along an étale map

The reverse direction (source at a point from target at the image) is
`HodgeAtoms.Stack.hasSpaceDimensionAt_of_etale_map`. Here is the forward direction: for a
presheaf morphism `θ : X' ⟶ X` whose base changes along scheme morphisms are étale, the local
dimension of `X` at `θ (ξ)` equals that of `X'` at `ξ`. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A presheaf morphism with étale base changes along scheme morphisms preserves the local
dimension of an algebraic space at a point. -/
theorem hasSpaceDimensionAt_of_etale_map_forward {X' X : SchemePresheaf.{u}}
    (hX' : IsAlgebraicSpace X') (hX : IsAlgebraicSpace X)
    {θ : X' ⟶ X} (hθ : MorphismProperty.presheaf @Etale θ)
    {K : Type u} [Field K] [IsAlgClosed K] (ξ' : X'.obj (op (Spec (CommRingCat.of K)))) {b : ℕ}
    (h : HasSpaceDimensionAt X' (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ'⟩) b) :
    HasSpaceDimensionAt X (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      θ.app (op (Spec (CommRingCat.of K))) ξ'⟩) b := by
  classical
  obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
  have hrep : yoneda.relativelyRepresentable θ := hθ.rep
  let W0 : Scheme.{u} := hrep.pullback a
  let fst : yoneda.obj W0 ⟶ X' := hrep.fst a
  let snd : W0 ⟶ U := hrep.snd a
  have hsq : IsPullback fst (yoneda.map snd) θ a := hrep.isPullback a
  have hfstEt : MorphismProperty.presheaf @Etale fst :=
    (relative_isStableUnderBaseChange @Etale).of_isPullback hsq.flip ha.etale
  have hfstSurj : MorphismProperty.presheaf @Surjective fst :=
    (relative_isStableUnderBaseChange @Surjective).of_isPullback hsq.flip ha.surjective
  have hsndEt : Etale snd := hθ.property a fst snd hsq
  let π'' : EtalePresentation X' := ⟨W0, fst, ⟨hfstEt, hfstSurj⟩⟩
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K π'' ξ'
  have hw' : fst.app (op (Spec (CommRingCat.of K))) w = ξ' := hw
  -- the comparison `yoneda.map w ≫ fst = yonedaEquiv.symm ξ'`
  have hcomp : yoneda.map w ≫ fst = yonedaEquiv.symm ξ' := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hw'.trans (Equiv.apply_symm_apply yonedaEquiv ξ').symm
  -- points on the source side
  have hpt' : Points.map fst (schemePoint W0 (w (IsLocalRing.closedPoint K))) =
      Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ'⟩ := by
    have hsq' : yoneda.map w ≫ fst =
        yoneda.map (𝟙 (Spec (CommRingCat.of K))) ≫ yonedaEquiv.symm ξ' := by
      rw [← hcomp]
      simp
    exact points_map_schemePoint_of_square fst ξ' w (𝟙 _) hsq' (IsLocalRing.closedPoint K)
  have hdimW : TauCeti.topologicalKrullDimAt W0 (w (IsLocalRing.closedPoint K)) =
      ((b : ℕ∞) : WithBot ℕ∞) := by
    refine spaceDimensionAnyPresentation hX' h π'' (w (IsLocalRing.closedPoint K)) ?_
    exact hpt'
  -- the point of U
  let v : U := snd (w (IsLocalRing.closedPoint K))
  have hdimU : TauCeti.topologicalKrullDimAt U v = ((b : ℕ∞) : WithBot ℕ∞) := by
    have h1 : TauCeti.topologicalKrullDimAt W0 (w (IsLocalRing.closedPoint K)) =
        TauCeti.topologicalKrullDimAt U v := by
      rw [tauCeti_topologicalKrullDimAt_eq_stacks, tauCeti_topologicalKrullDimAt_eq_stacks]
      exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale snd _
    rw [← h1]
    exact hdimW
  -- points of U and X
  have hmap : Points.map a (schemePoint U v) = Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      θ.app (op (Spec (CommRingCat.of K))) ξ'⟩ := by
    have hmid : yoneda.map w ≫ yoneda.map snd ≫ a = yonedaEquiv.symm ξ' ≫ θ := by
      calc yoneda.map w ≫ yoneda.map snd ≫ a
          = yoneda.map w ≫ (yoneda.map snd ≫ a) := rfl
        _ = yoneda.map w ≫ fst ≫ θ := by rw [hsq.w]
        _ = (yoneda.map w ≫ fst) ≫ θ := by rw [Category.assoc]
        _ = yonedaEquiv.symm ξ' ≫ θ := by rw [hcomp]
    have hmid2 : yonedaEquiv.symm ξ' ≫ θ =
        yonedaEquiv.symm (θ.app (op (Spec (CommRingCat.of K))) ξ') :=
      yonedaEquiv_symm_naturality_right (Spec (CommRingCat.of K)) θ ξ'
    have hsq' : yoneda.map (w ≫ snd) ≫ a =
        yoneda.map (𝟙 (Spec (CommRingCat.of K))) ≫
          yonedaEquiv.symm (θ.app (op (Spec (CommRingCat.of K))) ξ') := by
      rw [Functor.map_comp, Category.assoc, hmid, hmid2]
      simp
    exact points_map_schemePoint_of_square a (θ.app _ ξ') (w ≫ snd) (𝟙 _) hsq'
      (IsLocalRing.closedPoint K)
  exact ⟨⟨U, a, ha⟩, v, hmap, hdimU⟩

end HodgeAtoms.Stack
