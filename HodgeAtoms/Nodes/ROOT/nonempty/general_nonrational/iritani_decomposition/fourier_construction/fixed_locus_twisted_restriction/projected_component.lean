module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_lift_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unique_component
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.chart_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
/-- A projected complex point transfers its ordered shape to the indicated component. -/
theorem bigJFixed_projected_component
    (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (m : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let n := m+1
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (z : R.stackOver.X.toSchPseudofunctor.obj ⟨op S⟩),
    (∀ u : S, ConnectedComponents.mk (StackPoints.ofObj (X := R.stackOver.X) z u) = c) →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op pt)
    ∀ (x : X.stack.val.obj ⟨op pt⟩),
      Nonempty (((R.toOriginalOver.left.app ⟨op S⟩).toFunctor.obj z) ≅
        (inclFibre (F := X.stack.val) S (𝟙 S)).obj x) →
    ∀ g : Σ t, effectiveNumericalCurveClasses F.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom),
    IsBigJFixedShape Y F i x.obj g →
    ∃ w : (I c).stack.val.obj ⟨op pt⟩,
      IsBigJFixedShape Y F i (((I c).equivariant.app ⟨q⟩).toFunctor.obj w).obj g := by
  intro n X R I c z hc pt q x he g hx
  let := (torusReparametrizations_isFiltered hT).1
  let E := (R.toOriginalOver.left.app ⟨op S⟩).toFunctor
  let J := inclFibre (F := X.stack.val) S (𝟙 S)
  have hcl := stableMapFixedStack_closedImmersion 1 Y n β R
  have dm : IsSeparatedDMFiniteType R.stackOver := by
    obtain ⟨Z,u,hu,-⟩ := closedSubstack_of_stackClosedImmersion R.toOriginalOver hcl
    obtain ⟨v,hv,-⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv v hv
      (isSeparatedDMFiniteType_closedSubstack X.toStackOver X.isDM Z)
  obtain ⟨d,⟨o,⟨eo⟩⟩,_⟩ := bigJFixed_unique_component R.stackOver dm
    (fun c => OnBase (I c).stack) (fun c => (I c).component)
    (fun c => (I c).isComponent) S z
  have hd : c = d := by
    let u := IsLocalRing.closedPoint ℂ
    rw [← hc u]
    have hm : StackPoints.ofObj (X := R.stackOver.X) z u ∈ Set.range (stackPointsMap (I d).component.left) := by
      refine ⟨StackPoints.ofObj o u,?_⟩
      rw [stackPointsMap_ofObj_eq]
      exact ofObj_eq_of_iso eo u
    rw [isStackConnectedComponentInclusion_range_eq (I d).isComponent] at hm
    exact hm
  subst d
  obtain ⟨f,w,hw⟩ := exists_inclFibre_obj_eq (F := (I c).stack.val) o
  obtain ⟨e⟩ := he
  have ar : Nonempty ((((I c).component.left.vcomp R.toOriginalOver.left).app
      ⟨op S⟩).toFunctor.obj o ≅ J.obj x) := ⟨E.mapIso eo ≪≫ e⟩
  rw [← hw] at ar
  obtain ⟨a⟩ := ar
  let y := ((I c).equivariant.app
    ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj (op (Over.mk f))⟩).toFunctor.obj w
  obtain ⟨h⟩ := fixedComponent_evaluation_hom X R.toOriginalOver (I c)
    (W := X.toStackOver.X) (𝟙 _) S f w y HEq.rfl
  have ho : (inclFibre (F := X.stack.val) S f).obj y ⟶ J.obj x := h ≫ a.hom
  have : IsIso ho := @IsGroupoid.all_isIso _ _ (X.toStackOver.X.isGroupoid S) _ _ ho
  have iso : (inclFibre (F := X.stack.val) S f).obj y ≅ J.obj x := asIso ho
  have hf : f = 𝟙 S := eq_of_inclFibre_iso iso
  subst f
  exact ⟨w,bigJFixed_shape_iso Y F i (J.preimageIso iso).inv.hom g hx⟩
end HodgeAtoms
