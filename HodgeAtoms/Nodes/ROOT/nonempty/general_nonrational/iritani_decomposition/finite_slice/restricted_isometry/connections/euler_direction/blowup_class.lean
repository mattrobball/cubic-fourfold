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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler_direction.tensor_pow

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

/-- The second-cohomology complexification of the blowup tangent class: pullback of
`c₁(TX)` minus `(r-1)` times the exceptional divisor class. -/
theorem finiteSlice_euler_blowup_c1
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    (cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).hom.hom
        (complexifiedTangentChernClass (smoothCenterBlowupVariety X I r hr codimension)) =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over))) 2).hom
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).hom.hom (complexifiedTangentChernClass X)) -
        ((r : ℂ) - 1) • masterExceptionalDivisorClass X.over I g := by
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hdims := masterBlowup_dimensions X I r hr codimension
  have hdX : TopologicalSpace.dim Xt.over.left = TopologicalSpace.dim X.over.left := hdims.2.1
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
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Xt.over.hom := by
    rw [← hdX]
    exact SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  letI : AlgebraicGeometry.IsIntegral Bl[X.over,I].left := Xt.isIntegral
  letI : Smooth Bl[X.over,I].hom := Xt.smooth
  letI : AlgebraicGeometry.IsProjective Bl[X.over,I].hom := by exact Xt.projective
  letI : SecondCountableTopology (ComplexPoint Bl[X.over,I]) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Bl[X.over,I])
  letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩
  letI : Xt.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨Xt.structureMap⟩
  letI : Smooth (X.scheme ↘ Spec (CommRingCat.of ℂ)) := X.smooth
  letI : Smooth (Xt.scheme ↘ Spec (CommRingCat.of ℂ)) := Xt.smooth
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.of_isIntegral _
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (Xt.scheme ↘ Spec (CommRingCat.of ℂ)) := by
    rw [← hdX]
    exact SmoothOfRelativeDimension.of_isIntegral _
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) Bl[X.over,I].hom := by
    rw [← hdX]
    exact SmoothOfRelativeDimension.of_isIntegral Xt.over.hom
  letI : SecondCountableTopology (ComplexPoint Xt.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Xt.over)
  letI : SecondCountableTopology (ComplexPoint X.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := X.over)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left - r)
      (I.subschemeι ≫ X.over.hom) := by
    have h1 := SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
    have h2 : TopologicalSpace.dim I.subscheme = TopologicalSpace.dim X.over.left - r := by
      have hz : TopologicalSpace.dim Z.over.left = TopologicalSpace.dim I.subscheme := rfl
      omega
    rwa [h2] at h1
  let OD : TauCeti.AlgebraicGeometry.InvertibleSheaf Bl[X.over,I].left :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I.exceptionalDivisor
      ((AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible
        I.exceptionalDivisor).mpr
        (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
  have hpow : ∀ n : ℕ, algebraicLineBundleFirstChernClass Bl[X.over,I]
        (TopologicalSpace.dim X.over.left) (TauCeti.tensorPow OD n) =
      (n : ℤ) • algebraicLineBundleFirstChernClass Bl[X.over,I]
        (TopologicalSpace.dim X.over.left) OD :=
    fun n => finiteSlice_euler_tensorPow_c1 (TopologicalSpace.dim X.over.left) OD n
  obtain ⟨eBlow⟩ := blowupCanonicalDetIso X.over.hom (TopologicalSpace.dim X.over.left) r I
    hr (by omega)
  obtain ⟨eDetXt⟩ := (determinant_tangent_iso_dual_canonical Xt.over
    (TopologicalSpace.dim X.over.left)).1
  obtain ⟨eDetX⟩ := (determinant_tangent_iso_dual_canonical X.over
    (TopologicalSpace.dim X.over.left)).1
  have hdetXt : (tangentFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)).1 =
      algebraicLineBundleFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
          (R := ℂ) (X := Xt.scheme) (TopologicalSpace.dim X.over.left)) := by
    show algebraicLineBundleFirstChernClass Bl[X.over,I] _
        ⟨(ihom (canonicalSheaf Bl[X.over,I] _)).obj
          (SheafOfModules.unit Bl[X.over,I].left.ringCatSheaf), _⟩ = _
    obtain ⟨E, hEobj, hEdet⟩ := exists_tangentDeterminant_eq (R := ℂ) (X := Xt.scheme) (TopologicalSpace.dim X.over.left)
    rw [hEdet]
    refine algebraicLineBundleFirstChernClass_of_iso _ _ ⟨?_⟩
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj, hEobj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact eDetXt.symm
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
  have hInt : (tangentFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)).1 =
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over)))
          (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 -
        ((r - 1 : ℕ) : ℤ) • algebraicLineBundleFirstChernClass Bl[X.over,I]
          (TopologicalSpace.dim X.over.left) OD := by
    calc (tangentFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)).1
        = algebraicLineBundleFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
              (R := ℂ) (X := Xt.scheme) (TopologicalSpace.dim X.over.left)) := hdetXt
      _ = algebraicLineBundleFirstChernClass Bl[X.over,I]
            (TopologicalSpace.dim X.over.left)
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback I.blowUpπ).obj
                (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
                  (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left)))
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
                (TauCeti.tensorPow OD (r - 1)))) :=
          algebraicLineBundleFirstChernClass_of_iso _ _
            ⟨(SheafOfModules.isInvertible Bl[X.over,I].left).ι.mapIso eBlow⟩
      _ = algebraicLineBundleFirstChernClass Bl[X.over,I]
            (TopologicalSpace.dim X.over.left)
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback I.blowUpπ).obj
              (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
                (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left))) +
          algebraicLineBundleFirstChernClass Bl[X.over,I]
            (TopologicalSpace.dim X.over.left)
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
              (TauCeti.tensorPow OD (r - 1))) :=
          algebraicLineBundleFirstChernClass_tensor _ _ _ _
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over)))
            (tangentFirstChernClass X.over (TopologicalSpace.dim X.over.left)).1 -
          ((r - 1 : ℕ) : ℤ) • algebraicLineBundleFirstChernClass Bl[X.over,I]
            (TopologicalSpace.dim X.over.left) OD := by
          have hpb := algebraicLineBundleFirstChernClass_pullback Bl[X.over,I] X.over
            (TopologicalSpace.dim X.over.left) (TopologicalSpace.dim X.over.left)
            (Over.homMk I.blowUpπ rfl)
            (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangentDeterminant
              (R := ℂ) (X := X.scheme) (TopologicalSpace.dim X.over.left))
          rw [algebraicLineBundleFirstChernClass_dual, hpow]
          erw [← hpb]
          rw [hdetX, sub_eq_add_neg]
  have hExc : complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2
        (algebraicLineBundleFirstChernClass Bl[X.over,I]
          (TopologicalSpace.dim X.over.left) OD) =
      masterExceptionalDivisorClass X.over I g := by
    have hdimord : h.ordinaryAmbientDimension = TopologicalSpace.dim X.over.left := by
      haveI := h.ordinaryAmbientSmooth
      have e1 := SmoothOfRelativeDimension.dim_eq Bl[X.over,I].hom h.ordinaryAmbientDimension
      have e2 := SmoothOfRelativeDimension.dim_eq Bl[X.over,I].hom
        (TopologicalSpace.dim X.over.left)
      omega
    have hexc := masterExceptionalDivisorClass_eq_complexIntegralClass X.over I g h
    simp only [hdimord] at hexc
    conv_rhs => rw [hexc]
    congr 1
    refine algebraicLineBundleFirstChernClass_of_iso _ _ ?_
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    haveI : IsIso (CategoryTheory.MonoidalClosed.curry
        ((CategoryTheory.ihom.ev I.exceptionalDivisor.toModules).app
          (SheafOfModules.unit Bl[X.over,I].left.ringCatSheaf))) := by
      have h1 : CategoryTheory.MonoidalClosed.curry
          ((CategoryTheory.ihom.ev I.exceptionalDivisor.toModules).app
            (SheafOfModules.unit Bl[X.over,I].left.ringCatSheaf)) = 𝟙 _ := by
        rw [CategoryTheory.MonoidalClosed.curry_eq_iff]
        exact (CategoryTheory.MonoidalClosed.uncurry_id_eq_ev _ _).symm
      rw [h1]; infer_instance
    obtain ⟨c, -⟩ := exists_iso_ihom_of_isIso_curry
      ((CategoryTheory.ihom.ev I.exceptionalDivisor.toModules).app
        (SheafOfModules.unit Bl[X.over,I].left.ringCatSheaf))
      (sheafToModulesIso I.exceptionalDivisor).symm (Iso.refl _)
    exact ⟨c⟩
  have h1 := congrArg (complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2) hInt
  have h0 : complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2
      (0 : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Bl[X.over,I])) 2) = 0 := by
    have hh := complexIntegralClass_add (TopCat.of (ComplexPoint Bl[X.over,I])) 2
      (0 : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Bl[X.over,I])) 2) 0
    simpa using hh
  have hzsmul : ∀ (n : ℕ) (a : AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (ComplexPoint Bl[X.over,I])) 2),
      complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2 ((n : ℤ) • a) =
        (n : ℤ) • complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2 a := by
    intro n a
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.cast_succ, add_zsmul, one_zsmul, complexIntegralClass_add, ih, add_zsmul, one_zsmul]
  rw [sub_eq_add_neg, complexIntegralClass_add, complexIntegralClass_neg, hzsmul,
    ← complexIntegralClass_singularCohomologyMap] at h1
  have hcochXt : (cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).hom.hom
        (complexifiedTangentChernClass Xt) =
      complexIntegralClass (TopCat.of (ComplexPoint Bl[X.over,I])) 2
        (tangentFirstChernClass Bl[X.over,I] (TopologicalSpace.dim X.over.left)).1 := by
    have hh := hcoch Xt
    simp only [hdX] at hh
    exact hh
  rw [← hcochXt, ← hcoch X, hExc] at h1
  have hcast : ((r : ℂ) - 1) • masterExceptionalDivisorClass X.over I g =
      (((r - 1 : ℕ) : ℤ)) • masterExceptionalDivisorClass X.over I g := by
    have he : ((r : ℂ) - 1) = ((((r - 1 : ℕ) : ℤ)) : ℂ) := by
      rw [Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [he, Int.cast_smul_eq_zsmul]
  rw [sub_eq_add_neg, hcast]
  exact h1

end HodgeAtoms
