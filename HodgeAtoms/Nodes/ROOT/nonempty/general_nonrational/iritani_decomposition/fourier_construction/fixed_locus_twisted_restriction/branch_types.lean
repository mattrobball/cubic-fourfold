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
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_recover_degree
import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
public noncomputable section
public noncomputable section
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
open scoped Classical

/-- In fixed arity and numerical degree, isomorphic complex marked maps
from two projected arms determine equal homology and fixed-component labels. -/
theorem bigJFixed_branch_types (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (k : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom) :
    let J := ↥(representedStableMapNumericalFiber Y d)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : J → {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun j : J =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k+1) j.val.2 (𝟙 T)
    ∀ R : ∀ j, ReparametrizedHomotopyFixedData (Z j).stack (Z j).action,
    let K := fun j => ConnectedComponents (StackPoints (R j).stackOver.X)
    ∀ [∀ j, Fintype (K j)] (inc : ∀ j c, FixedComponentLocalizationInclusion (Z j)
        (R j).toOriginalOver c) (ok : ∀ j, K j → Prop),
    let e := fun j => (Fintype.equivFin (K j)).symm
    let U := Σ j, {a : Fin (Fintype.card (K j)) // ok j (e j a)}
    let I := fun x : U => inc x.1 (e x.1 x.2.val)
    let pt := Over.mk (𝟙 S)
    let arm := fun (x : U) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I x).stack)) =>
      ((sliceMapOfStackOverHom (F := B) (H := (Z x.1).stack)
        (cmp (cmp p (I x).component) (R x.1).toOriginalOver)).app ⟨op pt⟩).toFunctor
    ∀ (x y : U) (B B' : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I x).stack))
      (p' : StackOver.Hom (OnBase B') (OnBase (I y).stack))
      (z : B.val.obj ⟨op pt⟩) (z' : B'.val.obj ⟨op pt⟩),
      (((arm x B p).obj z).obj ≅ ((arm y B' p').obj z').obj) → x = y := by
  intro J
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc ok e U I pt arm x y B B' p p' z z' iso
  have hdeg (x : U) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (I x).stack)) (z : B.val.obj ⟨op pt⟩) :
      markedMapFibreDegree Y.scheme Y.structureMap (k+1)
        ((markedMapPull Y.structureMap (k+1) (𝟙 pt)).obj ((arm x B p).obj z).obj) = x.1.val.2 :=
    degreeStableMapProperty_fibreDegree Y (𝟙 pt) _ ((arm x B p).obj z).property
  have heq : x.1 = y.1 := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((mem_representedStableMapNumericalFiber Y d _).mp x.1.property).2.trans
        ((mem_representedStableMapNumericalFiber Y d _).mp y.1.property).2.symm
    · exact (hdeg x B p z).symm.trans ((markedMapFibreDegree_eq_of_iso _ _ _
        ((markedMapPull Y.structureMap (k+1) (𝟙 pt)).mapIso iso)).trans (hdeg y B' p' z'))
  obtain ⟨j,a⟩ := x
  obtain ⟨j',a'⟩ := y
  change j = j' at heq
  subst j'
  let X := Z j
  let r := (R j).toOriginalOver
  let E := (r.left.app ⟨op S⟩).toFunctor
  let L := inclFibre (F := X.stack.val) S (𝟙 S)
  let c := fun a : {a : Fin (Fintype.card (K j)) // ok j (e j a)} => e j a.val
  let lift := fun (a : {a : Fin (Fintype.card (K j)) // ok j (e j a)}) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (inc j (c a)).stack)) (z : B.val.obj ⟨op pt⟩) =>
    ((inc j (c a)).component.left.app ⟨op S⟩).toFunctor.obj
      ((p.left.app ⟨op S⟩).toFunctor.obj ((inclFibre (F := B.val) S (𝟙 S)).obj z))
  have fact (a) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (inc j (c a)).stack)) (z : B.val.obj ⟨op pt⟩) :
      E.obj (lift a B p z) = L.obj ((arm ⟨j,a⟩ B p).obj z) := by
    let φ := cmp (cmp p (inc j (c a)).component) r
    let q := sliceMapOfStackOverHom (F := B) (H := X.stack) φ
    change (φ.left.app ⟨op S⟩).toFunctor.obj ((inclFibre (F := B.val) S (𝟙 S)).obj z) = _
    rw [← sliceMapExtension_app (F := B) (H := X.stack) φ S]
    exact Functor.congr_obj (sliceMap_inclFibre_eq q S (𝟙 S)) z
  have hclosed : Stack.IsClosedImmersion r.left := by
    let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
    exact stableMapFixedStack_closedImmersion 1 Y (k+1) j.val.2 (R j)
  obtain ⟨hf,hg⟩ := isClosedImmersion_fibrewise_fullyFaithful _ hclosed S
  let eqv : (arm ⟨j,a⟩ B p).obj z ≅ (arm ⟨j,a'⟩ B' p').obj z' :=
    ObjectProperty.isoMk _ iso
  let w : lift a B p z ≅ lift a' B' p' z' := E.preimageIso
    (eqToIso (fact a B p z) ≪≫ L.mapIso eqv ≪≫ (eqToIso (fact a' B' p' z')).symm)
  let t := IsLocalRing.closedPoint ℂ
  have read (a) (B : FppfSliceStack S)
      (p : StackOver.Hom (OnBase B) (OnBase (inc j (c a)).stack)) (z : B.val.obj ⟨op pt⟩) :
      ConnectedComponents.mk (StackPoints.ofObj (X := (R j).stackOver.X) (lift a B p z) t) = c a := by
    change StackPoints.ofObj (X := (R j).stackOver.X) (lift a B p z) t ∈
      {x | ConnectedComponents.mk x = c a}
    apply (isStackConnectedComponentInclusion_range_eq (inc j (c a)).isComponent).le
    refine ⟨StackPoints.ofObj ((p.left.app ⟨op S⟩).toFunctor.obj
      ((inclFibre (F := B.val) S (𝟙 S)).obj z)) t,?_⟩
    rw [stackPointsMap_ofObj_eq]
  have ha : c a = c a' := (read a B p z).symm.trans
    ((congrArg ConnectedComponents.mk (ofObj_eq_of_iso w t)).trans (read a' B' p' z'))
  exact congrArg (Sigma.mk j) (Subtype.ext ((e j).injective ha))

end HodgeAtoms
