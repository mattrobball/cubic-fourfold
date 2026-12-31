module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
public import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_homology_sum
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fiber_assembly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre_dimension
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_partition
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_chart_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public section
open Opposite
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

theorem verticalChartHomotopy
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    (_hspec : a₀ = mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)) :
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
    ∀ (Y₁ : Over p₀.quotient.left)
      (eB₁ : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY₁ : ComplexPoint ((Over.map p₀.quotient.hom).obj Y₁) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates₁ : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels₁ : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover₁ : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Y₁),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates₁ u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels₁.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Y₁
        p₀.torsorObject.π cover₁ coordinates₁ eB₁ eY₁ →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Y₁ cover₁ →
      ∀ (φ : Y₁ ≅ Yb), cover₁ ≫ (Over.map p₀.quotient.hom).map φ.hom = cover →
      ∀ (n : ℕ) (P : Over S)
        (eA : P ≅ (Over.map p₀.quotient.hom).obj (∏ᶜ fun _ : Fin n => Y₁)) (i : Fin n),
        ContinuousMap.Homotopic
          (complexAnalytification.map (eA.hom ≫ (Over.map p₀.quotient.hom).map
            (Pi.π (fun _ : Fin n => Y₁) i ≫ φ.hom)) ≫ TopCat.ofHom eY.toContinuousMap).hom
          (complexAnalytification.map eA.hom ≫
            (geometricBorelEvaluationProjections s n p₀.quotient Y₁ eB₁ eY₁).2 i).hom := by
  intro p₀
  let _ := p₀.action
  let _ := p₀.torsorObject.act
  intro Yb eB eY coordinates labels cover hc hC _ Y₁ eB₁ eY₁ coordinates₁ labels₁ cover₁
    hc₁ hC₁ _ φ hφ n P eA i
  let row : Fin (s + 1) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)) :=
    { toFun := fun j => (⟨0⟩, ⟨j⟩)
      invFun := fun x => x.2.down
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl }
  let σ := (row.trans labels.symm).trans (labels₁.trans row.symm)
  have hσ : ∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s+1)),
      (coordinates u).val j = (coordinates₁ u).val (σ j) := by
    intro u j
    have hj : labels₁.symm (row (σ j)) = labels.symm (row j) := by
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rw [hc, hc₁]
    change labels₁.symm (⟨0⟩, ⟨σ j⟩) = labels.symm (⟨0⟩, ⟨j⟩) at hj
    rw [hj]
  let g := (complexAnalytification.map eA.hom ≫
    (geometricBorelEvaluationProjections s n p₀.quotient Y₁ eB₁ eY₁).2 i).hom
  let π := Pi.π (fun _ : Fin n => Y₁) i
  have he : (complexAnalytification.map (eA.hom ≫ (Over.map p₀.quotient.hom).map
      (π ≫ φ.hom)) ≫ TopCat.ofHom eY.toContinuousMap).hom =
      (borelApproximationPerm (ComplexPoint W.over) s σ).hom.comp g := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    apply ContinuousMap.ext
    intro x
    let y := Point.map eA.hom x
    change eY (Point.map ((Over.map p₀.quotient.hom).map φ.hom)
      (Point.map ((Over.map p₀.quotient.hom).map π) y)) =
      borelApproximationPerm (ComplexPoint W.over) s σ
        ((geometricBorelEvaluationProjections s n p₀.quotient Y₁ eB₁ eY₁).2 i y)
    rw [geometricBorelEvaluationProjections_snd_apply]
    exact borelAssociatedBundleChart_eY_comp_perm hC₁ hC φ.hom hφ σ hσ _
  rw [he]
  exact (borelApproximationPerm_homotopic_id (ComplexPoint W.over) s σ).comp
    (ContinuousMap.Homotopic.refl g)

end HodgeAtoms
