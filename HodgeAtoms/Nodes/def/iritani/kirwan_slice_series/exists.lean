module
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ramified_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The finite slice series of the blowup exist. -/
theorem isKirwanSliceSeries_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i) :
    ∃ V U ΨW, IsKirwanSliceSeries X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt V U ΨW := by
  let K := Idx(ιX,ιZ,r)
  let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let stride : ℕ := if Even r then 1 else 2
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hi := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have hw := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hdeg : ∀ a, (deg a : ZMod 2) = p a := by
    rintro (i | i)
    · exact Int.cast_natCast _
    · show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, add_zero]
  have hs : 0 < stride := by unfold stride; split <;> decide
  obtain ⟨Tθ, Vθ, hT, hV, hpar⟩ := exists_ramifiedSliceInverse p eW hen.1 hen.2 stride hs
    maps.1 hi.1 hi.2 (fun d => lat.1.2.2.2 d.val)
    (fun d => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g d.val)
    deg hdeg hw.1
  obtain ⟨A, B, C, hc⟩ := iritaniFiniteSliceComparisonColumns_exists X I r hr codimension g
    ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP
  obtain ⟨Aθ, Φθ, ha, hx, hz⟩ := IritaniFiniteSliceComparisonColumns.signedMatrices X I r hr
    codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C hc bXt hXt
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hc
  have hu : IsUnit Aθ := by
    refine (signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r))))
      p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
      (fun j k => A j 0 0 k) ?_ Aθ (fun i j k z => ha i j 0 0 k z)).1
    intro j k
    rw [hXt]
    exact ha0 j k
  obtain ⟨σ, hσ⟩ := loopBulkSubstitution_ringHom p eW hen.1 hen.2 Vθ
    (fun i => ((isAdmissibleCoordinateInverse_iff p eW Tθ Vθ).mp hV i).1) hpar
  obtain ⟨-, V, hVi, -, hV0, hVs, -, -⟩ := finiteSliceNormalizedSeries_blowup_inverse X I r hr
    codimension g h bX bZ uX uZ N frame.basis one frame.degree hOne frame.homogeneous P hP bXt
    hXt ampleW
  choose U hU using fun i : K => hVs (Sum.elim maps.2.1
    (fun i : Σ d, Fin (r - 1) × ιZ d => maps.2.2 i.2.1 ⟨i.1, i.2.2⟩) i)
  exact ⟨V, U, (Φθ * Ring.inverse Aθ).map σ,
    ⟨(isAdmissibleCoordinateInverse_iff p eW maps.1 V).mpr fun i => ⟨hV0 i, hVi i⟩, hU,
      A, B, C, Aθ, Φθ, Tθ, Vθ, hc, hT, hV, ha, hx, hz, hu, fun i j => hσ _⟩⟩

end HodgeAtoms
