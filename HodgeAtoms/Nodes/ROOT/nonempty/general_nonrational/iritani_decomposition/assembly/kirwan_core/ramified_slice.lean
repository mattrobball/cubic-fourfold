module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_data
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- On the Kirwan slice, ramification commutes with the inverse of the normalized map. -/
theorem kirwanRamifiedInverse
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint X.over)))
    (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hOneX hOneZ i)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (c : Fin N ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let e := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
    let T := (finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hOneX hOneZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ω).1
    let stride : ℕ := if Even r then 1 else 2
    ∀ (V Tθ Vθ : K → 𝒮(p,e,LaurentSeries ℂ)),
      IsAdmissibleCoordinateInverse p e T V →
      (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((T i).coeff d).coeff m).coeff (k / stride) else 0) →
      IsAdmissibleCoordinateInverse p e Tθ Vθ →
      (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) ∧
      (∀ i d n, ((Vθ i).coeff d).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = p i) ∧
      (∀ i d m k, (((Vθ i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((V i).coeff d).coeff m).coeff (k / stride) else 0) := by
  intro K p e T stride V Tθ Vθ hV₀ hT hV
  let w : K → ℤ := Sum.elim (fun i => (i.1 : ℤ)) (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hwdeg : ∀ i, (w i : ZMod 2) = p i := by
    rintro (i | ⟨q,l,i⟩) <;> simp [w, p, show (2 : ZMod 2) = 0 from by decide]
  have ht0 := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ
    hOneX hOneZ N frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ω
  have hhom := (finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h
    bX bZ hOneX hOneZ N frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ω).1
  have hpos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω
  have htpar : ∀ i β n, ((T i).coeff β).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = p i := by
    intro i β n hh
    have hex : ∃ k, (((T i).coeff β).coeff n).coeff k ≠ 0 := by
      by_contra! h0
      exact hh (HahnSeries.ext (funext fun k => (h0 k).trans (by simp)))
    obtain ⟨k,hk⟩ := hex
    refine (oddDegree_eq_of_weight p w hwdeg n _ k (w i)
      (equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g β.val) ?_).trans (hwdeg i)
    exact Classical.byContradiction fun hn => hk (hhom i β n k hn)
  exact kirwanSliceSeries_substitution_data p e hpos.1 hpos.2 (if Even r then 1 else 2)
    (by split <;> decide) T V Tθ Vθ ht0.1 ht0.2 htpar hT hV₀ hV

end HodgeAtoms
