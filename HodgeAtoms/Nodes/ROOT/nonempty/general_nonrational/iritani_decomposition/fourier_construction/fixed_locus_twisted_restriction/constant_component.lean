module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_section
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import TauCeti.CategoryTheory.Discrete.Basic

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A family over a connected reduced scheme lifts to the specified
presentation of the component containing its image. -/
theorem bigJFixed_component_factor {B : Scheme.{0}} (X : StackOver B)
    (A : ConnectedComponents (StackPoints X.X) → StackOver B)
    (j : ∀ c, StackOver.Hom (A c) X)
    (hj : ∀ c, IsStackConnectedComponentInclusion (j c).left c)
    (U : Scheme.{0}) [ConnectedSpace U] [IsReduced U]
    (z : X.X.toSchPseudofunctor.obj ⟨op U⟩) :
    ∃ d, ∃ w : (A d).X.toSchPseudofunctor.obj ⟨op U⟩,
      Nonempty (((j d).left.app ⟨op U⟩).toFunctor.obj w ≅ z) := by
  let p := StackPoints.ofObj (X := X.X) z
  have hp : Continuous p := ofObj_continuous z
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let d := ConnectedComponents.mk (p u)
  have hm (t : U) : p t ∈ Set.range (stackPointsMap (j d).left) := by
    rw [isStackConnectedComponentInclusion_range_eq (hj d)]
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq
      ((isPreconnected_range hp).subset_connectedComponent (Set.mem_range_self t)
        (Set.mem_range_self u)))
  obtain ⟨Z,e,_,hc,he⟩ := closedSubstack_of_stackClosedImmersion (j d)
    (isStackConnectedComponentInclusion_isClosedImmersion (hj d))
  have hcomp := stackPointsMap_comp_of_iso e.left (Z.inclusionOver X).left (j d).left
    (eqToIso (congrArg Over.Hom.left hc))
  refine ⟨d,(he U z).mp (Z.mem_of_isReduced_of_points z ?_)⟩
  intro t
  obtain ⟨a,ha⟩ := hm t
  refine ⟨stackPointsMap e.left a,?_⟩
  have hmap (q : dmFiniteTypeProperStacks.points Z.toStack) :
      Z.pointsMap q = stackPointsMap (Z.inclusionOver X).left q := by
    induction q using Quot.ind with
    | mk b =>
      obtain ⟨V,hV,x⟩ := b
      exact (stackPointsMap_mk (Z.inclusionOver X).left V hV x).symm
  exact (hmap _).trans ((congrFun hcomp a).trans ha)

theorem bigJFixed_constant_component (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over) (hi : IsTorusFixedComponent Y F i)
    (b : T ⟶ T) (hT : IsSplitTorusOver T) :
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := Mod.scalarRestriction b.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      ∃ d, ∃ w : (StackOver.ofSlice (I d).stack.val (I d).stack.property.1
        (I d).stack.property.2).X.toSchPseudofunctor.obj ⟨op F.over.left⟩,
        HEq ((((I d).component.left.vcomp (R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left)).app ⟨op F.over.left⟩).toFunctor.obj w)
          (ULift.up (Discrete.mk i.left) : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme))) := by
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T).X Y.over := Mod.scalarRestriction b.hom.hom Y.over
  intro X
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R I
  obtain ⟨z,hz⟩ := bigJFixed_constant_section Y F i hi b hT R
  obtain ⟨d,w,⟨hw⟩⟩ := bigJFixed_component_factor R.stackOver
    (fun c => StackOver.ofSlice (I c).stack.val (I c).stack.property.1 (I c).stack.property.2)
    (fun c => (I c).component) (fun c => (I c).isComponent) F.over.left z
  let E := ((R.toOriginalOver.left.vcomp
    (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left).app ⟨op F.over.left⟩).toFunctor
  have thin {p q : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme))} (g : p ⟶ q) : p = q :=
    IsDiscrete.eq_of_hom g
  exact ⟨d,w,(heq_of_eq (thin (E.map hw.hom))).trans hz⟩

end HodgeAtoms
