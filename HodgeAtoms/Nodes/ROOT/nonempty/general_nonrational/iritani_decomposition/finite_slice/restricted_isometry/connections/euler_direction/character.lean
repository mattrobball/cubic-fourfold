module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.pulled_back_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.vertical_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.kappa_transport
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.component_curve_pairing
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.euler_class.complexified_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_trivial
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.complex_integral_class
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_dimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.curry_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.additivity

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

set_option cleanup.letToHave false

/-- The numerical character and ramified weight of a class with the three Kirwan
restriction decompositions of `finiteSlice_euler_direction`: the character is half
the lattice grading and the weight is half the ramified degree. -/
theorem finiteSlice_euler_direction_character
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (g₀ : degenerationGeometry X.over I)
    (_ : g₀ = masterDegenerationGeometryStandard g) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : ModObj (Grp.X Ttor) W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Ttor).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
    let w4 := divisorChild4Weights X I r hr codimension g₀ g
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    ∀ (ξ : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2))
      (hxX : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint X.over) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent)
          (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
            (iF := g.infinityComponent) (by simp)) 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
              (complexifiedTangentChernClass X))) +
          (-1 : ℂ) • borelLambda (ComplexPoint X.over) ℂ)
      (hxZ : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Z[X.over,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent)
          (masterFixedInclusion_equivariant g coprod.inr
            (iF := g.centerComponent) (by simp)) 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))) 2).hom
              ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
                (complexifiedTangentChernClass X)))) +
          (1 - (r : ℂ)) • borelLambda (ComplexPoint Z[X.over,I]) ℂ)
      (hxXt : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Bl[X.over,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special)
          (masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
            (iF := g.special) (by simp)) 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Bl[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
              (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over))) 2).hom
              ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
                (complexifiedTangentChernClass X)) -
              (r : ℂ) • masterExceptionalDivisorClass X.over I g)) +
          (1 : ℂ) • borelLambda (ComplexPoint Bl[X.over,I]) ℂ),
      (∀ β : lat.2.1.1, w4.1 ξ β.val = (lat.1.2.2.2 β.val : ℂ) / 2) ∧
        w4.2.2 ξ = (du : ℂ) / 2 := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  letI : ModObj (Grp.X Ttor) W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ (Ttor).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  let w4 := divisorChild4Weights X I r hr codimension g₀ g
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  let du : ℤ := if Even (r : ℤ) then -2 else -1
  let Xt₀ := smoothCenterBlowupVariety X I r hr codimension
  letI : AlgebraicGeometry.IsIntegral Z[X.over,I].left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  letI : AlgebraicGeometry.IsIntegral Bl[X.over,I].left := Xt₀.isIntegral
  letI : IsProjective Bl[X.over,I].hom := Xt₀.projective
  letI : IsProjective Z[X.over,I].hom :=
    (masterCenterNormalData X I r hr codimension).1.projective
  letI : Smooth Z[X.over,I].hom := inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  letI : Smooth Bl[X.over,I].hom := Xt₀.smooth
  letI : PathConnectedSpace (ComplexPoint X.over) :=
    BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral X.over
  letI : PathConnectedSpace (ComplexPoint Z[X.over,I]) :=
    BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral Z[X.over,I]
  letI : PathConnectedSpace (ComplexPoint Bl[X.over,I]) :=
    BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral Bl[X.over,I]
  intro _ _ _ ξ hxX hxZ hxXt
  have hinf : ∀ (t : ℂˣ) (y : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • y) =
        t • Point.continuousMap g.infinityComponent y :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hcen : ∀ (t : ℂˣ) (y : ComplexPoint Z[X.over,I]),
      Point.continuousMap g.centerComponent (t • y) =
        t • Point.continuousMap g.centerComponent y :=
    masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp)
  have hspe : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X.over,I]),
      Point.continuousMap g.special (t • y) =
        t • Point.continuousMap g.special y :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
  letI : Smooth (X.scheme ↘ Spec (CommRingCat.of ℂ)) := X.smooth
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral (X.scheme ↘ Spec (CommRingCat.of ℂ))
  have hvert : ∀ v : Fin 3 → ℤ, w4.1 ξ (0, v) =
      (1 - (-1 : ℂ)) * (v 0 : ℂ) + (1 - (1 - (r : ℂ))) * (v 1 : ℂ) + 1 * (v 2 : ℂ) := by
    have hv := masterWeight_vertical X.over I r hr codimension g h hinf hcen hspe ξ
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X)) (-1)
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))) 2).hom ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X))) (1 - (r : ℂ))
      ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over))) 2).hom ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X)) -
        (r : ℂ) • masterExceptionalDivisorClass X.over I g) 1 hxX hxZ hxXt
    have hfst := divisorChild4Weights_fst X I r hr codimension g₀ g ξ
    intro v
    rw [hfst]
    exact hv v
  letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
  letI : Smooth (X.scheme ↘ Spec (CommRingCat.of ℂ)) := X.smooth
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral (X.scheme ↘ Spec (CommRingCat.of ℂ))
  have hd0 : ∀ y : oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker),
      w4.1 ξ (y, 0) =
        (degreeOnNumericalQuotient X.over.hom
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant (R := ℂ) (X := X.scheme)
            (TopologicalSpace.dim X.over.left)) y : ℂ) := by
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
      SmoothOfRelativeDimension.of_isIntegral X.over.hom
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := X.over)
    letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (X.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      SmoothOfRelativeDimension.of_isIntegral _
    letI : X.over.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
    letI : Smooth (X.over.left ↘ Spec (CommRingCat.of ℂ)) := X.smooth
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      SmoothOfRelativeDimension.of_isIntegral _
    have hW : eqToHom (masterBlowup_left X.over I) ≫
        (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom =
        (masterBlowup X.over I).hom := by
      rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
    have hcompX : (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom := by
      rw [Category.assoc, hW]
      exact Over.w g.infinityComponent
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hpropX : IsProper (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) := by
      have hcc : IsProper ((g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
          (masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) := by
        rw [hcompX]
        infer_instance
      exact IsProper.of_comp _ ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)
    letI := hpropX
    have hχ : ∀ β : borelGeneratedCurveSubgroup (masterBlowup X.over I),
        w4.1 ξ (MasterCurveCoordinate.finAddEquiv _
          (masterCurveCoordinates X.over I r hr codimension g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel
              (ComplexPoint (masterBlowup X.over I)) (borelGeneratedCurveSubgroup _)) β))) =
          (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (borelApproximation (ComplexPoint (masterBlowup X.over I)) 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation
              (ComplexPoint (masterBlowup X.over I)) 2) 2 β.val) := by
      intro β
      have hfst := divisorChild4Weights_fst X I r hr codimension g₀ g ξ
      rw [hfst]
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply, QuotientAddGroup.mk'_apply]
      exact masterNumericalCharacter_mk _ ξ _ β
    have hcoords := kirwanFixedComponentCoordinates X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    have hcomp_pair : ∀ y : oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker),
        w4.1 ξ (y, 0) =
          Classical.choose (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
              (complexifiedTangentChernClass X)) y := by
      intro y
      exact masterCharacter_component_eq_numPair X.over I r hr codimension g X
        g.infinityComponent hcompX (AddMonoidHom.inl _ (Fin 3 → ℤ))
        (fun y => hcoords.1 y) (fun _ => rfl) ξ (w4.1 ξ) hχ hinf _ (-1) hxX y
    have hcoch : ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
          (complexifiedTangentChernClass X)) =
        complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
          (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 := by
      rw [complexifiedTangentChernClass_eq_complexIntegralClass]
      show ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint X.over)))).toLinearEquiv.symm
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
          (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint X.over)))).toLinearEquiv
          (complexIntegralClass (TopCat.of (ComplexPoint X.over)) 2
            (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1)) = _
      exact LinearEquiv.symm_apply_apply _ _
    have htd : (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 =
        algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left)
          (tangentDeterminant (R := ℂ) (X := X.over.left)
            (TopologicalSpace.dim X.over.left)) :=
      tangentDeterminantFirstChern X (TopologicalSpace.dim X.over.left)
    have hpair : ∀ y : oneCycleGroup X.over.left ⧸
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker),
        Classical.choose (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2
            ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom
              (complexifiedTangentChernClass X)) y =
          (degreeOnNumericalQuotient X.over.hom
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
              (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left)) y : ℂ) := by
      intro y
      rw [hcoch, htd]
      exact numericalPairing_complexIntegral_chern X.over (TopologicalSpace.dim X.over.left)
        (TopologicalSpace.dim X.over.left) _ y
    intro y
    exact (hcomp_pair y).trans (hpair y)
  have hv2 : ∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1,
      β.val.2 2 = 0 := by
    intro β
    exact equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g β.property
  have hchar : ∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2.1.1,
      w4.1 ξ β.val =
        ((equivariantCurveLattice ℂ X.over I r hr codimension
          ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.2.2 β.val : ℂ) / 2 := by
    intro β
    have hdeg := equivariantCurveLattice_degree_apply X.over I r hr codimension
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
      (TopologicalSpace.dim X.over.left) β.val.1 β.val.2
    have hsplit : β.val = (β.val.1, 0) + (0, β.val.2) := by
      rw [Prod.mk_add_mk]; simp
    calc w4.1 ξ β.val
        = w4.1 ξ (β.val.1, 0) + w4.1 ξ (0, β.val.2) := by
          have h := map_add (w4.1 ξ) (β.val.1, (0 : Fin 3 → ℤ)) (0, β.val.2)
          simpa using h
      _ = (degreeOnNumericalQuotient X.over.hom
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant (R := ℂ) (X := X.scheme)
              (TopologicalSpace.dim X.over.left)) β.val.1 : ℂ) +
          (2 * (β.val.2 0 : ℂ) + (r : ℂ) * (β.val.2 1 : ℂ) + (β.val.2 2 : ℂ)) := by
          rw [hd0, hvert]
          push_cast
          ring
      _ = (lat.1.2.2.2 β.val : ℂ) / 2 := by
          have hβ : β.val = (β.val.1, β.val.2) := rfl
          rw [hβ, hdeg, hv2 β]
          push_cast
          ring
  have hwgoal : w4.2.2 ξ = (du : ℂ) / 2 := by
    have hw2 := (divisorChild4Weights_chi_w X I r hr codimension g₀ g ξ).2
    have hfst := divisorChild4Weights_fst X I r hr codimension g₀ g ξ
    have hs : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℂ) =
        if Even (r : ℤ) then (r : ℂ) - 1 else 2 * ((r : ℂ) - 1) := by
      by_cases hE : Even (r : ℤ)
      · rw [if_pos hE]
        unfold ramificationIndex
        rw [if_pos hE]
        show (((r : ℤ) - 1).toNat : ℂ) = (r : ℂ) - 1
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)]
        push_cast
        ring
      · rw [if_neg hE]
        unfold ramificationIndex
        rw [if_neg hE]
        show ((2 * ((r : ℤ) - 1)).toNat : ℂ) = 2 * ((r : ℂ) - 1)
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * ((r : ℤ) - 1) by omega)]
        push_cast
        ring
    have hr1 : ((r : ℂ) - 1) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : r ≠ 1))
    calc w4.2.2 ξ
        = w4.1 ξ (0, ![0, -1, 1]) /
            ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℂ) := by
          rw [hw2, ← hfst]
      _ = (1 - (r : ℂ)) / ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℂ) := by
          rw [hvert]
          simp
          ring
      _ = (du : ℂ) / 2 := by
          rw [hs]
          by_cases hE : Even (r : ℤ) <;> simp [du, hE] <;> field_simp [hr1] <;> ring
  exact ⟨hchar, hwgoal⟩

end HodgeAtoms
