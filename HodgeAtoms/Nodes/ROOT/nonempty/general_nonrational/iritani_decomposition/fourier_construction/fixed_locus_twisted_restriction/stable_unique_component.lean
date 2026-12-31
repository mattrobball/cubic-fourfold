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

theorem stableMapFixed_unique_component
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c)
      (U : Over S) [ConnectedSpace U.left] (x : X.stack.val.obj ⟨op U⟩),
      (∃ i : TorusReparametrizations T,
        (HomotopyFixedFiber.evaluateToFiber i.overTarget X.action U).essImage x) →
      ∃! c, ∃ y : (I c).stack.val.obj ⟨op U⟩,
        Nonempty (((sliceMapOfStackOverHom (F := (I c).stack) (H := X.stack)
          (cmp (I c).component R.toOriginalOver)).app ⟨op U⟩).toFunctor.obj y ≅ x) := by
  intro X R I U conn x h
  have := (torusReparametrizations_isFiltered hT).1
  obtain ⟨i,hi⟩ := h
  obtain ⟨w, ⟨hw⟩⟩ := (R.stages.stage_lift_iff i U.hom x).mpr (by
    rw [← R.stages.forget_essImage] at hi
    exact hi)
  let z := ((R.stageToColimitOver i).left.app ⟨op U.left⟩).toFunctor.obj w
  let θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0, 1}
    (⟨op U.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)).toPrelaxFunctor.map₂Iso
      (Classical.choice (R.stageEvaluationIso i))
  let E := (R.toOriginalOver.left.app ⟨op U.left⟩).toFunctor
  let J := inclFibre (F := X.stack.val) U.left U.hom
  let ez : E.obj z ≅ J.obj x := (Cat.Hom.toNatIso θ).app w ≪≫ hw
  have hc := stableMapFixedStack_closedImmersion 1 Y n β R
  obtain ⟨hf,hg⟩ := isClosedImmersion_fibrewise_fullyFaithful _ hc U.left
  have dm : IsSeparatedDMFiniteType R.stackOver := by
    obtain ⟨Z,u,hu,-⟩ := closedSubstack_of_stackClosedImmersion R.toOriginalOver hc
    obtain ⟨v,hv,-⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv u hu
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv v hv
      (isSeparatedDMFiniteType_closedSubstack X.toStackOver X.isDM Z)
  obtain ⟨c,⟨o,⟨eo⟩⟩,uniq⟩ := bigJFixed_unique_component R.stackOver dm
    (fun c => OnBase (I c).stack) (fun c => (I c).component)
    (fun c => (I c).isComponent) U.left z
  let φ := fun a => cmp (I a).component R.toOriginalOver
  let q := fun a => sliceMapOfStackOverHom (F := (I a).stack) (H := X.stack) (φ a)
  have fact (a) (g : U.left ⟶ S) (y : (I a).stack.val.obj ⟨op (Over.mk g)⟩) :
      ((φ a).left.app ⟨op U.left⟩).toFunctor.obj
        ((inclFibre (F := (I a).stack.val) U.left g).obj y) =
      (inclFibre (F := X.stack.val) U.left g).obj
        (((q a).app ⟨op (Over.mk g)⟩).toFunctor.obj y) := by
    rw [← sliceMapExtension_app (F := (I a).stack) (H := X.stack) (φ a) U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq (q a) U.left g) y
  refine ⟨c,?_,?_⟩
  · obtain ⟨g,y,hy⟩ := exists_inclFibre_obj_eq (F := (I c).stack.val) o
    have ar : Nonempty (((φ c).left.app ⟨op U.left⟩).toFunctor.obj o ≅ J.obj x) :=
      ⟨E.mapIso eo ≪≫ ez⟩
    rw [← hy,fact] at ar
    obtain ⟨a⟩ := ar
    have eg : g = U.hom := eq_of_inclFibre_iso a
    subst g
    exact ⟨y,⟨J.preimageIso a⟩⟩
  · rintro d ⟨y,⟨ey⟩⟩
    let a := (inclFibre (F := (I d).stack.val) U.left U.hom).obj y
    apply uniq d
    refine ⟨a,⟨E.preimageIso ?_⟩⟩
    exact eqToIso (fact d U.hom y) ≪≫ J.mapIso ey ≪≫ ez.symm
end HodgeAtoms
