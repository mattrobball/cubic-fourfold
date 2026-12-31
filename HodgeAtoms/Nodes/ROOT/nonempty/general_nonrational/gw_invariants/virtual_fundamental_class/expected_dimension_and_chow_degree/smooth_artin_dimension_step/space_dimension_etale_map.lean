module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_dimension_any_presentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension

/-! # Dimension of an algebraic space at a point along an étale map -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MorphismProperty

namespace HodgeAtoms.Stack

universe u

/-- If the base changes to schemes of a map `θ : X' ⟶ X` to an algebraic space are étale, then
the dimension of `X` at the image of a point of `X'` over an algebraically closed field is the
dimension of `X'` at that point. -/
theorem hasSpaceDimensionAt_of_etale_map {X' X : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X)
    (θ : X' ⟶ X)
    (hθ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ X),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X') (q : W ⟶ yoneda.obj Z),
        IsPullback k q θ z ∧ HoldsViaSome @Etale q)
    {K : Type u} [Field K] [IsAlgClosed K] (ξ' : X'.obj (op (Spec (CommRingCat.of K)))) {b : ℕ}
    (h : HasSpaceDimensionAt X (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      θ.app (op (Spec (CommRingCat.of K))) ξ'⟩) b) :
    HasSpaceDimensionAt X' (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ'⟩) b := by
  classical
  obtain ⟨π, v, hv, hdim⟩ := h
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K π
    (θ.app (op (Spec (CommRingCat.of K))) ξ')
  obtain ⟨W, k, q, hpb, ω, hω⟩ := hθ π.U π.a
  let β : ω.U ⟶ π.U := yoneda.preimage (ω.a ≫ q)
  have hβ : Etale β := hω
  have hβmap : yoneda.map β = ω.a ≫ q := yoneda.map_preimage _
  have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
      [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q ω.a →
      MorphismProperty.presheaf Q π.a → MorphismProperty.presheaf Q (ω.a ≫ k) := by
    intro Q _ _ hQω hQπ
    have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
      relative_isStableUnderBaseChange Q
    exact (MorphismProperty.presheaf Q).comp_mem _ _ hQω
      ((MorphismProperty.presheaf Q).of_isPullback hpb.flip hQπ)
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let ρ : EtalePresentation X' := ⟨ω.U, ω.a ≫ k,
    ⟨key @Etale ω.isEtaleAtlas.etale π.isEtaleAtlas.etale,
      key @Surjective ω.isEtaleAtlas.surjective π.isEtaleAtlas.surjective⟩⟩
  have hwmap : yoneda.map w ≫ π.a = yonedaEquiv.symm ξ' ≫ θ := by
    apply yonedaEquiv.injective
    have h1 : yonedaEquiv (yoneda.map w ≫ π.a) =
        π.a.app (op (Spec (CommRingCat.of K))) w := by simp [yonedaEquiv]
    have h2 : yonedaEquiv (yonedaEquiv.symm ξ' ≫ θ) =
        θ.app (op (Spec (CommRingCat.of K))) ξ' := by simp [yonedaEquiv]
    rw [h1, h2, hw]
  let η : yoneda.obj (Spec (CommRingCat.of K)) ⟶ W :=
    hpb.lift (yonedaEquiv.symm ξ') (yoneda.map w) hwmap.symm
  obtain ⟨w', hw'⟩ := algebraicallyClosedEtalePresentationPoint K ω (yonedaEquiv η)
  have e1 : yoneda.map w' ≫ ω.a = η := by
    apply yonedaEquiv.injective
    rw [← hw']
    simp [yonedaEquiv]
  have e2 : w' ≫ β = w := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hβmap, ← Category.assoc, e1]
    exact hpb.lift_snd _ _ _
  refine ⟨ρ, w' (IsLocalRing.closedPoint K), ?_, ?_⟩
  · refine points_map_schemePoint_of_square ρ.a ξ' w' (𝟙 _) ?_ (IsLocalRing.closedPoint K)
    change yoneda.map w' ≫ ω.a ≫ k = _
    rw [← Category.assoc, e1, CategoryTheory.Functor.map_id, Category.id_comp]
    exact hpb.lift_fst _ _ _
  · have h3 : TauCeti.topologicalKrullDimAt π.U (w (IsLocalRing.closedPoint K)) =
        ((b : ℕ∞) : WithBot ℕ∞) := by
      refine spaceDimensionAnyPresentation hX ⟨π, v, hv, hdim⟩ π _ ?_
      refine points_map_schemePoint_of_square π.a _ w (𝟙 _) ?_ (IsLocalRing.closedPoint K)
      rw [hwmap, CategoryTheory.Functor.map_id, Category.id_comp]
      apply yonedaEquiv.injective
      simp [yonedaEquiv]
    have h4 := Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale β
      (w' (IsLocalRing.closedPoint K))
    have h5 : β (w' (IsLocalRing.closedPoint K)) = w (IsLocalRing.closedPoint K) :=
      congrArg (fun φ : Spec (CommRingCat.of K) ⟶ π.U => φ (IsLocalRing.closedPoint K)) e2
    rw [stacksKrullDimAt_eq_tauCeti, stacksKrullDimAt_eq_tauCeti, h5] at h4
    exact h4.trans h3

end HodgeAtoms.Stack
