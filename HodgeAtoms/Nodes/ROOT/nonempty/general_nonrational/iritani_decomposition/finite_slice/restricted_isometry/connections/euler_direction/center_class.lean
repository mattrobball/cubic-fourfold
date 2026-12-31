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

/-- The second-cohomology complexification of the adjunction formula for the center:
pullback of `c₁(TX)` is `c₁(TZ)` plus the first Chern class of the normal bundle. -/
theorem finiteSlice_euler_adj_c1
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : SecondCountableTopology (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology
        (X := (masterCenterNormalData X I r hr codimension).1.over)
    (cochainModelComparison ℂ (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom.hom
        (complexifiedTangentChernClass (masterCenterNormalData X I r hr codimension).1) =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        ((masterCenterNormalData X I r hr codimension).2.1.hom ≫ (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)))) 2).hom
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X)) -
        complexIntegralClass (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2
          (algebraicVectorBundleFirstChernClass (masterCenterNormalData X I r hr codimension).1.over
            (TopologicalSpace.dim (masterCenterNormalData X I r hr codimension).1.over.left) r (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1) := by
  let cn := masterCenterNormalData X I r hr codimension
  let Z := cn.1
  let N := cn.2.2.2.2.2.2.1
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
  letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Z.structureMap⟩
  letI : Smooth (X.scheme ↘ Spec (CommRingCat.of ℂ)) := X.smooth
  letI : Smooth (Z.scheme ↘ Spec (CommRingCat.of ℂ)) := Z.smooth
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral _
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral _
  have hdims := masterBlowup_dimensions X I r hr codimension
  have hdZ : TopologicalSpace.dim Z.over.left + r = TopologicalSpace.dim X.over.left := hdims.2.2
  have hcoch : ∀ Y : SmoothProjectiveComplexVariety,
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).hom.hom
          (complexifiedTangentChernClass Y) =
        complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2
          (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1 := by
    intro Y
    rw [complexifiedTangentChernClass_eq_complexIntegralClass]
    show ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv.symm
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 2).mapIso
        (bettiHcCochainIso ℂ (TopCat.of (ComplexPoint Y.over)))).toLinearEquiv
        (complexIntegralClass (TopCat.of (ComplexPoint Y.over)) 2
          (tangentFirstChernClass Y.over (TopologicalSpace.dim Y.over.left)).1)) = _
    exact LinearEquiv.symm_apply_apply _ _
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Z.over.hom
  letI : SecondCountableTopology (ComplexPoint X.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := X.over)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  letI : AlgebraicGeometry.IsIntegral Z.over.left := Z.isIntegral
  haveI : AlgebraicGeometry.IsIntegral cn.fst.over.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral Z.over.left)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.fst.over.left) cn.fst.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  obtain ⟨eAdj⟩ := centerTangentDeterminantIso X Z
    (cn.2.1.hom.left ≫ I.subschemeι) r N ⟨cn.2.2.2.2.2.2.2.1⟩
  obtain ⟨eDetX⟩ := (determinant_tangent_iso_dual_canonical X.over
    (TopologicalSpace.dim X.over.left)).1
  obtain ⟨eDetZ⟩ := (determinant_tangent_iso_dual_canonical Z.over
    (TopologicalSpace.dim Z.over.left)).1
  have hdetX : (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 =
      algebraicLineBundleFirstChernClass X.over (TopologicalSpace.dim X.over.left)
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
          (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left)) := by
    show algebraicLineBundleFirstChernClass X.over _
        ⟨(ihom (canonicalSheaf X.over _)).obj
          (SheafOfModules.unit X.over.left.ringCatSheaf), _⟩ = _
    obtain ⟨E, hEobj, hEdet⟩ := exists_tangentDeterminant_eq (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left)
    rw [hEdet]
    refine algebraicLineBundleFirstChernClass_of_iso _ _ ⟨?_⟩
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj, hEobj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact eDetX.symm
  have hdetZ : (tangentFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)).1 =
      algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
          (R := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left)) := by
    show algebraicLineBundleFirstChernClass Z.over _
        ⟨(ihom (canonicalSheaf Z.over _)).obj
          (SheafOfModules.unit Z.over.left.ringCatSheaf), _⟩ = _
    obtain ⟨E, hEobj, hEdet⟩ := exists_tangentDeterminant_eq (R := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left)
    rw [hEdet]
    refine algebraicLineBundleFirstChernClass_of_iso _ _ ⟨?_⟩
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj, hEobj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact eDetZ.symm
  have hAdjInt : AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl)))
        (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 =
      (tangentFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)).1 +
        algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) := by
    calc AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl)))
          (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1
        = algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (cn.2.1.hom.left ≫ I.subschemeι)).obj
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
                (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left))) := by
          rw [hdetX]
          exact algebraicLineBundleFirstChernClass_pullback Z.over X.over
            (TopologicalSpace.dim Z.over.left) (TopologicalSpace.dim X.over.left)
            (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl) _
      _ = algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
                (R := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left))
              ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
                Z.scheme r).obj N)) :=
          algebraicLineBundleFirstChernClass_of_iso _ _
            ⟨(SheafOfModules.isInvertible Z.scheme).ι.mapIso eAdj⟩
      _ = algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
              (R := ℂ) (X := Z.scheme) (TopologicalSpace.dim Z.over.left)) +
          algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
            ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
              Z.scheme r).obj N) :=
          algebraicLineBundleFirstChernClass_tensor _ _ _ _
      _ = (tangentFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)).1 +
          algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
            ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
              Z.scheme r).obj N) := by
          rw [hdetZ]
  have hρeq : (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2 (algebraicVectorBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) r N)) = complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
      (algebraicLineBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left)
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) := by
    show complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
        (algebraicVectorBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) r N) = _
    rw [algebraicVectorBundleFirstChernClass_eq_determinant]
    congr 1
  have hAdjC : ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))) 2).hom ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X))) = (cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).hom.hom
        (complexifiedTangentChernClass Z) + (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2 (algebraicVectorBundleFirstChernClass Z.over (TopologicalSpace.dim Z.over.left) r N)) := by
    have h1 := congrArg (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2) hAdjInt
    simp only [complexIntegralClass_add] at h1
    rw [← complexIntegralClass_singularCohomologyMap] at h1
    rw [← hcoch Z, ← hcoch X, ← hρeq] at h1
    exact h1
  exact eq_sub_iff_add_eq.mpr hAdjC.symm

end HodgeAtoms
