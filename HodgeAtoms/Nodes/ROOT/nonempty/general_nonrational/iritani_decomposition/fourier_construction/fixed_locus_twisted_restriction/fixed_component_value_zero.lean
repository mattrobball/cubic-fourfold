module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_adjoint.component_shift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.lift.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.nonsep.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

local notation "pt₀" => Over.mk (𝟙 S)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 S)

/-- The value of the fixed components in one homology class is zero when the product of the
insertions restricts to zero on every family of fixed evaluations not separated by closed subschemes. -/
@[blueprint "HodgeAtoms.isStableMapFixedComponentValue_eq_zero"]
theorem isStableMapFixedComponentValue_eq_zero (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (t : Laur)
    (h : IsStableMapFixedComponentValue Y n β ins t)
    (hz : ∀ (M : TopCat.{0}) [Nonempty M],
      letI : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
      letI : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
      ∀ (ev : Fin n → C(M, ComplexPoint Y.over))
        (he : ∀ i (t : ℂˣ) (u : M), ev i (t • u) = t • ev i u),
        (∀ i, ∀ (F₁ F₂ : Over S) (i₁ : F₁ ⟶ Y.over) (i₂ : F₂ ⟶ Y.over)
              [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
              (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
              (∀ u, (∃ q, Point.map i₁ q = ev i u) ∨ ∃ q, Point.map i₂ q = ev i u) →
              (∀ u, ∃ q, Point.map i₁ q = ev i u) ∨ ∀ u, ∃ q, Point.map i₂ q = ev i u) →
        letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
        (∀ u : M, ∃ f : Stack.GenusZeroStableMap Y.over n β pt₀,
          ∀ i, evAt[Y, f, i] = (ev i u).left) →
        (List.ofFn fun i => borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i)).prod = 0) :
    t = 0 := by
  have hscalar : ∀ (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
      (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type))),
      bigJFixed_componentScalar A z 0 = 0 := by
    intro A _ _ z
    apply LaurentPolynomial.ext
    intro k
    have h0 := bigJFixed_componentScalar_smul_coeff A z
      (0 : Polynomial (OrdinaryCohomologyRing A ℂ)) (0 : ℂ) k
    simpa using h0
  obtain ⟨b, R, _hR, actS, _hactS, m, E, r₁, r₀, _hE, _hrank, _hdim,
    _Cfintype, I, x, coeff, χ, _hcoh, _hbχ, _hcoeff, summand, ht, hsumm⟩ :=
    (isStableMapFixedComponentValue_iff Y n β ins t).mp h
  rw [ht]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨proper, U, π, hc, he, hsc⟩ := hsumm c
  letI : MulAction ℂˣ (complexAlgebraicSpaceRealization.obj U) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (complexAlgebraicSpaceRealization.obj U))
  letI : ContinuousSMul ℂˣ (complexAlgebraicSpaceRealization.obj U) :=
    trivialTorusAction_continuousSMul _
  rw [hsc]
  have hne := @isStableMapFixedComponentValue_nonempty_coarse Y
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over)
      (torusReparametrizations_isFiltered ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩).1 n β R _ (I c) _ π hc
  have hz0 := @hz _ hne _ he (@isStableMapFixedComponentValue_nonsep Y
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over)
      (torusReparametrizations_isFiltered ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩).1 n β R _ (I c) _ π hc _
    (fun i z hz => @evaluation_coarseRealizationPointOfObject Y
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over)
      (torusReparametrizations_isFiltered ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩).1 n β R _ (I c) _ π hc z hz i))
    (@isStableMapFixedComponentValue_lift Y
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over)
      (torusReparametrizations_isFiltered ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩).1 n β R _ (I c) _ π hc)
  set P : Fin n → BorelCohomologyRing (complexAlgebraicSpaceRealization.obj U) ℂ :=
    fun i => borelCohomologyRingPullback (R := ℂ) _ (he i) (ins i) with hP
  have hP0 : (List.ofFn P).prod = 0 := hz0
  convert hscalar _ _ using 2
  rw [show (List.ofFn fun i => (borelTrivialActionPolynomialEquiv
        (complexAlgebraicSpaceRealization.obj U) (fun _ _ => rfl)).symm (P i)) =
      (List.ofFn P).map (borelTrivialActionPolynomialEquiv
        (complexAlgebraicSpaceRealization.obj U) (fun _ _ => rfl)).symm from
    List.map_ofFn.symm, ← map_list_prod, hP0, map_zero]
  exact inferInstance
  exact inferInstance

end HodgeAtoms

