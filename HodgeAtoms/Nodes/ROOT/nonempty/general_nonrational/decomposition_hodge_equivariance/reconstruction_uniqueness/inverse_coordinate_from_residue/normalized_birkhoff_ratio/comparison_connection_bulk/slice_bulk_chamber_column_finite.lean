module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.homogeneous_basis_inputs
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_phi_e0
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.regular_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.bulk_star_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import Mathlib.Data.Fintype.EquivFin
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- For each effective class, column and bulk monomial the blowup polynomial column has finite Laurent support. The lower bound comes from its Laurent series and the upper bound from positivity of the chamber energy. -/
@[blueprint "HodgeAtoms.slice_bulk_chamber_column_finite"]
theorem slice_bulk_chamber_column_finite
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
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
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    ∀ j (d : Wdeg) n, {k : ℤ | A j d n k ≠ 0}.Finite := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmθ hAθ
  classical
  let sRam : ℤ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let plain : K → ℕ := Sum.elim (fun a => a.1) (fun a => a.1)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  -- Finiteness of `{k : ℤ | A j d n k ≠ 0}` via `laurentSeries_coeff_low` + blowup chamber membership!
  obtain ⟨-, φXt, -, -, hφXt_pos, -⟩ := coneWeights_exists X I r hr codimension g
  obtain ⟨-, -, -, -, -, hQW2, -, -, -, -, -, -, -, -, -⟩ := coneE0_exists X I r hr codimension g
  have hsRam_eq : sRam = (stride : ℤ) * ((r : ℤ) - 1) := by
    dsimp only [sRam, stride]
    rw [ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)]
    by_cases he : Even r
    · have heZ : Even (r : ℤ) := by rcases he with ⟨k, hk⟩; exact ⟨k, by omega⟩
      simp [he, heZ]
    · have heZ : ¬ Even (r : ℤ) := by
        rintro ⟨k, hk⟩; apply he
        have hk0 : 0 ≤ k := by omega
        exact ⟨k.toNat, by omega⟩
      simp [he, heZ]
  have hsRam_pos : (0 : ℤ) < sRam := by
    have hstride_pos : (0 : ℤ) < (stride : ℤ) := by dsimp only [stride]; split_ifs <;> norm_num
    rw [hsRam_eq]; exact mul_pos hstride_pos (by omega)
  have hA_chamber : ∀ j (d : Wdeg) n k, A j d n k ≠ 0 →
      sRam ∣ k ∧ (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) ∈ lat.2.1.2.2 := by
    obtain ⟨mapsC, wordC, -, -, hcolC⟩ := (iritaniFiniteSliceComparisonColumns_iff
      X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C).mp hcols
    intro j d n k hne
    rw [(hcolC j d n k).1] at hne
    have hdiv : sRam ∣ k := by by_contra h; exact hne (ite_eq_right h)
    rw [ite_eq_left hdiv] at hne
    refine ⟨hdiv, ?_⟩
    by_contra hnot
    apply hne
    rw [finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_eq_zero fun m _ => ?_
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun q _ => ?_
    exact (mem_fourierTargetPositivePiece_iff.mp (mapsC.blowup q _).property).1 _ m
      (Or.inl fun hch => hnot hch.1)
  have hA_k_fin : ∀ j (d : Wdeg) n, {k : ℤ | A j d n k ≠ 0}.Finite := by
    intro j d n
    have hlo_all : ∀ i : K, ∃ lo : ℤ, ∀ k < lo, (((Aθ i j).coeff d).coeff n).coeff k = 0 :=
      fun i => laurentSeries_coeff_low (((Aθ i j).coeff d).coeff n)
    choose lo hlo using hlo_all
    let loMin : ℤ := if hne : (Finset.univ : Finset K).Nonempty then Finset.univ.inf' hne lo else 0
    have hq_mem : ((0 : N₁[X.over]), (![0, 1, -1] : Fin 3 → ℤ)) ∈ lat.2.1.2.2 :=
      AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
    have hq_ne : ((0 : N₁[X.over]), (![0, 1, -1] : Fin 3 → ℤ)) ≠ 0 := by
      intro h0
      have := congrArg (fun x : N₁[X.over] × (Fin 3 → ℤ) => x.2 1) h0
      simp at this
    have hφq_pos : 0 < φXt ((0 : N₁[X.over]), ![0, 1, -1]) := hφXt_pos _ hq_mem hq_ne
    let hiMax : ℤ := sRam * (Int.floor (φXt d.val / φXt ((0 : N₁[X.over]), ![0, 1, -1])) + 1)
    refine (Finset.Icc loMin hiMax).finite_toSet.subset fun k hk => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · by_contra hlt
      push Not at hlt
      have hex_z : ∃ z : ℕ, (A j d n k).coeff z ≠ 0 := by
        by_contra hall; push Not at hall
        exact hk (Polynomial.ext fun z => hall z)
      obtain ⟨z, hz⟩ := hex_z
      have hex_i : ∃ i : K, bXt.repr ((A j d n k).coeff z) i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hz (bXt.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
      obtain ⟨i, hi⟩ := hex_i
      have hneK : (Finset.univ : Finset K).Nonempty := ⟨i, Finset.mem_univ i⟩
      have hkli : k < lo i := lt_of_lt_of_le hlt (by dsimp only [loMin]; rw [dif_pos hneK]; exact Finset.inf'_le lo (Finset.mem_univ i))
      have hc0 : coefW (Aθ i j) d n k (z : ℤ) = 0 := by
        dsimp only [coefW]; rw [hlo i k hkli]; rfl
      rw [hAθ i j d n k (z : ℤ), if_pos (Int.natCast_nonneg z), Int.toNat_natCast] at hc0
      have hsgn_ne : sgn n (plain i) ≠ 0 := by
        dsimp only [sgn]; exact pow_ne_zero _ (by norm_num)
      exact mul_ne_zero hsgn_ne hi hc0
    · obtain ⟨hdiv, hch⟩ := hA_chamber j d n k hk
      have hch_eq : (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) =
          d.val - (k / sRam) • ((0 : N₁[X.over]), ![0, 1, -1]) := by
        have hd2 : d.val.2 2 = 0 := hQW2 d.val d.property
        refine Prod.ext ?_ ?_
        · change d.val.1 = d.val.1 - (k / sRam) • (0 : N₁[X.over])
          rw [smul_zero,sub_zero]
        funext idx
        change _ = d.val.2 idx - (k / sRam) • (![0, 1, -1] : Fin 3 → ℤ) idx
        fin_cases idx <;> simp [hd2]
      have hφ_nn : 0 ≤ φXt (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) := by
        by_cases h0 : (d.val.1, ![d.val.2 0, d.val.2 1 - k / sRam, k / sRam]) = 0
        · rw [h0, map_zero]
        · exact le_of_lt (hφXt_pos _ hch h0)
      rw [hch_eq, map_sub, map_zsmul, zsmul_eq_mul] at hφ_nn
      have hq_le : ((k / sRam : ℤ) : ℝ) ≤ φXt d.val / φXt ((0 : N₁[X.over]), ![0, 1, -1]) :=
        (le_div_iff₀ hφq_pos).mpr (by linarith)
      have hq_floor : k / sRam ≤ Int.floor (φXt d.val / φXt ((0 : N₁[X.over]), ![0, 1, -1])) :=
        Int.le_floor.mpr hq_le
      have hk_eq : k = sRam * (k / sRam) := (Int.mul_ediv_cancel' hdiv).symm
      rw [hk_eq]
      dsimp only [hiMax]
      exact mul_le_mul_of_nonneg_left (by omega) (le_of_lt hsRam_pos)
  exact hA_k_fin

end HodgeAtoms
