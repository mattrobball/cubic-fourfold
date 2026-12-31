module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.base_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.piece_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.lift_over.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_partition
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Let `Y'` be the base change of `Y ⟶ B` along a closed immersion `i : B' ⟶ B`. The stable maps to `Y` of
the class `β`, contracted in `B`, whose image lies over `B'` are the disjoint union of the stable maps to `Y'`,
over the classes whose image is `β`. -/
@[blueprint "HodgeAtoms.Stack.stableMap_baseChange_partition"]
theorem stableMap_baseChange_partition {B B' : Scheme.{0}} (b₀ : B ⟶ SC) [IsProjective b₀]
    (i : B' ⟶ B) [AlgebraicGeometry.IsClosedImmersion i] (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap) (p' : V'.scheme ⟶ B')
    (hp' : p' ≫ i ≫ b₀ = V'.structureMap) (u : V'.scheme ⟶ V.scheme)
    (sq : IsPullback u p' p i) [Smooth p] [Smooth p'] [IsProper p'] :
    ∀ (j : V'.over ⟶ V.over) (_ : j.left = u) [AlgebraicGeometry.IsClosedImmersion j.left]
      (n : ℕ) (m : Fin n) (δ : effectiveNumericalCurveClasses V'.structureMap)
      (_ : properNumericalCurvePushforward (v := V'.structureMap) (w := i ≫ b₀) p' hp' δ.val = 0)
      (_ : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
        numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
      (β : IntegralSingularHomology 2 (ComplexPoint V.over))
      (_ : β ∈ representedStableMapHomologyClasses V.over (numericalInclusionPushforward j.left (Over.w j) δ))
      (α : sliceExtension (stableMapSlicePseudofunctor p' n) ⟶
        sliceExtension (stableMapSlicePseudofunctor p n))
      (_ : IsStableMapTargetChange (Over.mk p) (Over.mk p') i u n α),
    let M := stableMapDMRealization V n β
    let M' := fun β' => stableMapDMRealization V' n β'
    let A : StackOver SC := ⟨schemeStack B, schemeStackMap b₀⟩
    let A' : StackOver SC := ⟨schemeStack B', schemeStackMap (i ≫ b₀)⟩
    ∀ (iS : StackOver.Hom A' A) (_ : iS.left = schemeStackMap i) (t : StackOver.Hom M A)
      (Φ : St[M.X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
      (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n)) ≅ t.left))
      (_ : IsVerticalForm V p b₀ hp n m β Φ),
    let W := StackOver.twoFibreProduct t iS
    let J : schemePower V'.over n ⟶ schemePower V.over n :=
      schemePowerLift V.over n (fun k => (Over.homMk
        (WidePullback.π (fun _ : Fin n => V'.over.hom) k)
        (WidePullback.π_arrow (fun _ : Fin n => V'.over.hom) k) : schemePower V'.over n ⟶ V'.over) ≫ j)
    ∃ h : ∀ β' : IntegralSingularHomology 2 (ComplexPoint V'.over),
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β →
          StackOver.Hom (M' β') W,
      (∀ β' hβ', Nonempty
        ((((show St[(M' β').X] ⟶ St[W.X] from (h β' hβ').left) ≫
            (show St[W.X] ⟶ St[M.X] from (StackOver.twoFibreProductFst t iS).left)) ≫
          (show St[M.X] ⟶ St[schemeStack (schemePower V.over n).left] from
            (evaluationProductMorphism V n β).left)) ≅
        ((show St[(M' β').X] ⟶ St[schemeStack (schemePower V'.over n).left] from
            (evaluationProductMorphism V' n β').left) ≫
          (show St[schemeStack (schemePower V'.over n).left] ⟶ St[schemeStack (schemePower V.over n).left]
            from schemeStackMap J.left)))) ∧
      (∀ β' hβ' (Φ' : St[(M' β').X] ⟶ sliceExtension (stableMapSlicePseudofunctor p' n)),
        IsVerticalForm V' p' (i ≫ b₀) hp' n m β' Φ' →
        Nonempty ((((show St[(M' β').X] ⟶ St[W.X] from (h β' hβ').left) ≫
          (show St[W.X] ⟶ St[M.X] from (StackOver.twoFibreProductFst t iS).left)) ≫ Φ) ≅ Φ' ≫ α)) ∧
      (∀ β' hβ' T, ((h β' hβ').left.app T).toFunctor.Full ∧ ((h β' hβ').left.app T).toFunctor.Faithful) ∧
      (∀ β' hβ', representableOpenImmersion W.X.toSchPseudofunctor (M' β').X.toSchPseudofunctor
        (h β' hβ').left) ∧
      ∃ part : ConePresentationPartition W
          {β' // β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)},
        ∀ x (T : Scheme.{0}) (w : W.X.toSchPseudofunctor.obj ⟨op T⟩),
          (∃ y, Nonempty (((h x.1 ((Finset.mem_filter (p := fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)).mp x.2).2).left.app ⟨op T⟩).toFunctor.obj y ≅ w)) ↔
            (part.piece x).objects.prop ⟨op T⟩ w := by
  intro j hj hjinst n m δ hδ0 hδuniq β hβrep α hα M M' A A' iS hiS t Φ hΦt hΦv W J
  subst u
  haveI : Mono i :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono i).mp inferInstance |>.2
  haveI : Mono j.left :=
    (AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono j.left).mp hjinst |>.2
  let f : St[W.X] ⟶ St[M.X] := (StackOver.twoFibreProductFst t iS).left
  let s : St[W.X] ⟶ St[schemeStack B'] := (StackOver.twoFibreProductSnd t iS).left
  let t₀ : St[M.X] ⟶ St[schemeStack B] := t.left
  have base := stackBaseMonoLift (A := A) (A' := A') (M := M) i rfl rfl iS t (heq_of_eq hiS)
  have cell : f ≫ t₀ ≅ s ≫ schemeStackMap i := by
    rw [← hiS]
    exact twoFibreProductComm t₀ (show St[schemeStack B'] ⟶ St[schemeStack B] from iS.left)
  obtain ⟨a,⟨ea⟩,fa,ca⟩ := stableMapVerticalLiftOver b₀ i V V' p hp p' j.left sq
    n m β α hα Φ hΦv f base.1 s t₀ hΦt cell
  have c := (degreeVerticalComparison V p b₀ hp n m β Φ).mp hΦv
  have key := fun γ e => stableMapDegreePiece i V V' p p' j sq.w n m β γ e W f
    (fun T => (base.1 T).2) t₀ Φ hΦt.some c (fun N k hk => base.2 N k (by
      rw [hiS]
      exact hk))
  let h := fun γ e => (key γ e).choose
  have fh := fun γ e => (key γ e).choose_spec.1
  have vh := fun γ e => degreePieceVertical V V' p' (i ≫ b₀) hp' j n m β γ f a ca
    (h γ e).left (key γ e).choose_spec.2.1
  refine ⟨h, fun γ e => (key γ e).choose_spec.2.2, ?_, fh, ?_⟩
  · intro γ e Φ' hΦ'
    let l : St[(M' γ).X] ⟶ St[W.X] := (h γ e).left
    obtain ⟨d⟩ := (vh γ e).2 Φ' hΦ'
    exact ⟨(α_ l f Φ) ≪≫ whiskerLeftIso l ea.symm ≪≫ (α_ l a α).symm ≪≫
      whiskerRightIso d α⟩
  · exact verticalDegreePartition V V' j n δ hδuniq β hβrep W p' (i ≫ b₀) hp' m
      (degreeAsSlice V n β f) a fa ca h fh (fun γ e => (vh γ e).1)

end HodgeAtoms.Stack
