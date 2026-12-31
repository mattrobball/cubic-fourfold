module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.exponent_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.positive_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.blowup_product_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_ramified_repr
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Max

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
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
local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- For fixed column index `j`, curve degree `d`, and bulk monomial `u`, the blowup comparison
column family `A j d u k` is supported on a bounded interval of ramified exponents `k ∈ [lo, hi]`:
the lower bound comes from `Aθ`'s Hahn series support and the upper bound from the blowup chamber
cone `Ct` via the ample energy functional. -/
theorem comparison_divisor_blowup_column_bounds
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (A : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (B : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (Aθ : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      (𝒮(Sum.elim (fun i : Σ q, ιX q => (i.1 : ZMod 2)) (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ZMod 2)),
        masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW, A∞)))
    (hcols : IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C)
    (hAθ : ∀ i j d m k z,
      ((((Aθ i j).coeff d).coeff m).coeff k).coeff z =
        if 0 ≤ z then (-1 : ℂ) ^ (TauCeti.oddDegree
            (Sum.elim (fun a : Σ q, ιX q => (a.1 : ZMod 2)) (fun a : Σ q, Fin (r - 1) × ιZ q => (a.1 : ZMod 2))) m *
            Sum.elim (fun a => a.1) (fun a => a.1) i) *
          bXt.repr ((A j d m k).coeff z.toNat) i else 0) :
    ∀ (j : Idx(ιX,ιZ,r)) (d : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
      (u : Idx(ιX,ιZ,r) →₀ ℕ),
      ∃ lo hi : ℤ, ∀ k : ℤ, A j d u k ≠ 0 → lo ≤ k ∧ k ≤ hi := by
  let K := Idx(ιX,ιZ,r)
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let Wdeg := lat.2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
  let aExp : Λ := (0, ![0, -1, 1])
  obtain ⟨hpos_eW, _⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hcoord := masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g
  let proj : Λ →+ masterOrdinaryCoordinateSubgroup N₁[X.over] :=
    { toFun := fun v => ⟨(v.1, ![v.2 0, v.2 1, 0]), rfl⟩
      map_zero' := Subtype.ext (Prod.ext rfl (funext fun idx => by fin_cases idx <;> rfl))
      map_add' := fun u₁ v₁ => Subtype.ext (Prod.ext rfl (funext fun idx => by fin_cases idx <;> rfl)) }
  let Eord : Λ →+ ℝ := (masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW).comp proj
  have hEord_QW : ∀ q ∈ Wdeg, 0 ≤ Eord q := by
    intro q hq
    have hq0 : q.2 2 = 0 := by obtain ⟨δ, _, hδ⟩ := hq; rw [← hδ]; rfl
    have hproj : proj q = masterEffectiveToOrdinary X.over I r hr codimension g ⟨q, hq⟩ := by
      apply Subtype.ext; rw [masterEffectiveToOrdinary_val X.over I r hr codimension g ⟨q, hq⟩]
      exact Prod.ext rfl (funext fun idx => by fin_cases idx <;> simp [proj, hq0])
    have heq : Eord q = eW ⟨q, hq⟩ := by
      change masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW (proj q) = _
      rw [hproj, ← masterEffectiveEnergy_eq_masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW ⟨q, hq⟩]
    rw [heq]
    by_cases h0 : (⟨q, hq⟩ : Wdeg) = 0
    · rw [h0, map_zero]
    · exact (hpos_eW _ h0).le
  have hEord_010_pos : 0 < Eord (0, ![0, 1, 0]) := by
    have hyQ : (0, ![0, 1, 0]) ∈ Wdeg :=
      (BlowupCoefficientRings.blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g).2
    have hproj : proj (0, ![0, 1, 0]) =
        masterEffectiveToOrdinary X.over I r hr codimension g ⟨(0, ![0, 1, 0]), hyQ⟩ := by
      apply Subtype.ext; rw [masterEffectiveToOrdinary_val X.over I r hr codimension g ⟨(0, ![0, 1, 0]), hyQ⟩]
      exact Prod.ext rfl (funext fun idx => by fin_cases idx <;> rfl)
    have heq : Eord (0, ![0, 1, 0]) = eW ⟨(0, ![0, 1, 0]), hyQ⟩ := by
      change masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW (proj _) = _
      rw [hproj, ← masterEffectiveEnergy_eq_masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW _]
    rw [heq]
    refine hpos_eW _ fun h0 => ?_
    have h1 := congrFun (congrArg Prod.snd (congrArg Subtype.val h0)) 1
    simp at h1
  have hEord_g1 : Eord (0, ![0, 1, -1]) = Eord (0, ![0, 1, 0]) :=
    congrArg (masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW)
      (Subtype.ext (Prod.ext rfl (funext fun idx => by fin_cases idx <;> rfl)))
  have hEord_g2 : Eord (0, ![0, 0, 1]) = 0 := by
    have h0 : proj (0, ![0, 0, 1]) = 0 :=
      Subtype.ext (Prod.ext rfl (funext fun idx => by fin_cases idx <;> rfl))
    change masterOrdinaryEnergy X.over I r hr codimension g hcoord ampleW (proj _) = 0
    rw [h0, map_zero]
  have hEord_Ct : ∀ c ∈ lat.2.1.2.2, 0 ≤ Eord c := by
    intro c hc
    have hc' : c ∈ lat.2.1.2.2 := hc
    rw [fourierInputCt_eq X I r hr codimension g] at hc'
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := AddSubmonoid.mem_sup.mp hc'
    obtain ⟨q, hq, w₁, hw₁, rfl⟩ := AddSubmonoid.mem_sup.mp hu₁
    obtain ⟨a₁, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hw₁
    obtain ⟨b₁, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hv₁
    rw [map_add, map_add, map_nsmul, map_nsmul, hEord_g1, hEord_g2, smul_zero, add_zero, nsmul_eq_mul]
    exact add_nonneg (hEord_QW q hq) (mul_nonneg (Nat.cast_nonneg a₁) hEord_010_pos.le)
  have hsRam_pos : (0 : ℤ) < sRam := by
    dsimp only [sRam]
    rw [ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)]
    by_cases he : Even (r : ℤ) <;> simp [he] <;> omega
  have hEord_aExp : Eord aExp = -Eord (0, ![0, 1, 0]) := by
    have hneg : aExp = -((0, ![0, 1, -1]) : Λ) :=
      Prod.ext neg_zero.symm (funext fun idx => by fin_cases idx <;> rfl)
    rw [hneg, map_neg, hEord_g1]
  obtain ⟨mapsC, _, _, _, hCeq⟩ := (iritaniFiniteSliceComparisonColumns_iff
    X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C).mp hcols
  intro j d' u
  have hlo : ∃ lo : ℤ, ∀ k' : ℤ, A j d' u k' ≠ 0 → lo ≤ k' := by
    have hHahn : ∀ i : K, ∃ lo_i : ℤ, ∀ k' < lo_i, (((Aθ i j).coeff d').coeff u).coeff k' = 0 := by
      intro i
      let x : A∞ := ((Aθ i j).coeff d').coeff u
      by_cases hs : x.support.Nonempty
      · refine ⟨(HahnSeries.isWF_support x).min hs, fun k' hk' => ?_⟩
        by_contra hne
        exact not_lt_of_ge ((HahnSeries.isWF_support x).min_le hs ((HahnSeries.mem_support x k').mpr hne)) hk'
      · refine ⟨0, fun k' _ => ?_⟩
        by_contra hne
        have hmem : k' ∈ x.support := (HahnSeries.mem_support x k').mpr hne
        rw [Set.not_nonempty_iff_eq_empty.mp hs] at hmem; exact Set.notMem_empty k' hmem
    let lo : ℤ := if hne : (Finset.univ : Finset K).Nonempty then
      (Finset.univ.image fun i : K => (hHahn i).choose).min' (Finset.image_nonempty.mpr hne) else 0
    refine ⟨lo, fun k' hk' => ?_⟩
    by_contra hlt; push Not at hlt
    apply hk'
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n' => ?_)
    change (A j d' u k').coeff n' = (0 : Polynomial _).coeff n'
    rw [Polynomial.coeff_zero]
    refine bXt.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    have hneK : (Finset.univ : Finset K).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hle_i : lo ≤ (hHahn i).choose := by
      dsimp only [lo]; rw [dite_eq_left hneK]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hAθ0 := (hHahn i).choose_spec k' (lt_of_lt_of_le hlt hle_i)
    have hcoef0 : ((((Aθ i j).coeff d').coeff u).coeff k').coeff (n' : ℤ) = 0 := by
      rw [hAθ0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [hAθ i j d' u k' (n' : ℤ), ite_eq_left (Int.natCast_nonneg n'), Int.toNat_natCast] at hcoef0
    exact (mul_eq_zero.mp hcoef0).resolve_left (pow_ne_zero _ (by norm_num))
  have hhi : ∃ hi : ℤ, ∀ k' : ℤ, A j d' u k' ≠ 0 → k' ≤ hi := by
    refine ⟨sRam * (Int.floor (Eord d'.val / Eord (0, ![0, 1, 0])) + 1), fun k' hk' => ?_⟩
    have hAeq := (hCeq j d' u k').1
    rw [hAeq] at hk'
    have hdiv : sRam ∣ k' := by by_contra hnd; exact hk' (ite_eq_right hnd)
    rw [ite_eq_left hdiv] at hk'
    obtain ⟨mu, _, _, hmu_ne⟩ := finiteSliceRestrictionCoefficient_exists_term _ _ _ _ hk'
    obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmu_ne
    let chamberIndex : Λ := (d'.val.1, ![d'.val.2 0, d'.val.2 1 - k' / sRam, k' / sRam])
    have hmem_Ct : chamberIndex ∈ lat.2.1.2.2 := by
      by_contra hnot
      apply hq_ne
      exact (mem_fourierTargetPositivePiece_iff.mp (mapsC.blowup q _).property).1
        (chamberIndex, 0) mu (Or.inl fun hch => hnot hch.1)
    have hch_eq : chamberIndex = d'.val + (k' / sRam) • aExp := by
      have hd2 : d'.val.2 2 = 0 := by obtain ⟨δ, _, hδ⟩ := d'.2; rw [← hδ]; rfl
      refine Prod.ext (by change d'.val.1 = d'.val.1 + (k' / sRam) • (0 : N₁[X.over]); rw [smul_zero, add_zero])
        (funext fun idx => ?_)
      change ![d'.val.2 0, d'.val.2 1 - k' / sRam, k' / sRam] idx =
        d'.val.2 idx + (k' / sRam) • (![0, -1, 1] : Fin 3 → ℤ) idx
      fin_cases idx <;> simp [hd2, sub_eq_add_neg]
    have hnn := hEord_Ct chamberIndex hmem_Ct
    rw [hch_eq, map_add, map_zsmul, hEord_aExp, zsmul_eq_mul] at hnn
    have hdiv_le : ((k' / sRam : ℤ) : ℝ) ≤ Eord d'.val / Eord (0, ![0, 1, 0]) := by
      rw [le_div_iff₀ hEord_010_pos]; linarith
    have hfloor : k' / sRam ≤ Int.floor (Eord d'.val / Eord (0, ![0, 1, 0])) :=
      Int.le_floor.mpr hdiv_le
    have hk'_eq : k' = sRam * (k' / sRam) := (Int.mul_ediv_cancel' hdiv).symm
    rw [hk'_eq]
    exact mul_le_mul_of_nonneg_left (by omega) hsRam_pos.le
  obtain ⟨lo, hlo⟩ := hlo; obtain ⟨hi, hhi⟩ := hhi
  exact ⟨lo, hi, fun k' hk' => ⟨hlo k' hk', hhi k' hk'⟩⟩

/-- Parity preservation, degree-bound `Nbound` support control, decomposition finiteness, and
`bulkProdOrd`-gated bulk Laurent lower bounds for the blowup finite-slice point `τY_slice` and
blowup columns `vY₀`. -/
theorem comparison_divisor_blowup_slice_bounds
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
    (hbXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i)
    {nY : ℕ} (cY : Module.Basis (Fin nY) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (dY : Fin nY → ℕ) (hcY : ∀ o, ∃ x, cY o = DirectSum.of _ (dY o) x)
    (BY : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (corY : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hInY : OrdinaryFundamentalSolutionInputs (smoothCenterBlowupVariety X I r hr codimension) BY corY)
    (A : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hA_bounds : ∀ j d u, ∃ lo hi : ℤ, ∀ k : ℤ, A j d u k ≠ 0 → lo ≤ k ∧ k ≤ hi) :
    let K := Idx(ιX,ιZ,r)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let sRam : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)
    let aExp : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    let τY_slice (l : L) (m : K →₀ ℕ) : HY :=
      if l.1 ∈ Wdeg ∧ sRam ∣ l.2 then
        finiteSliceBlowupMap X I r hr codimension g h bX bZ uX uZ N frame.basis frame.degree P
          inferInstance inferInstance (l.1 + (l.2 / sRam) • aExp) m
      else 0
    let vY₀ (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if hl : l.1 ∈ Wdeg then A j ⟨l.1, hl⟩ m l.2 else 0
    (∃ Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ,
      ∀ l' u k, τY_slice (l', k) u ≠ 0 →
        l' ∈ Wdeg ∧ (l', u) ≠ 0 ∧ -((Nbound l' u : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l' u : ℕ) : ℤ)) ∧
    (∀ l m q, (τY_slice l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun i e => (e : ℤ) * deg i))) ∧
    (∀ a l m, {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
      (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
      τY_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
      ∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0}.Finite) ∧
    (∀ (a : K) (o α : Fin nY) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Xt.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ)))
          (P₁ : Fin nY →₀ ℕ) (i₀ : Fin nY),
          (exY dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          τY_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τY_slice y.1 y.2 ≠ 0) →
          cY.repr (bulkProdOrd Xt cY (fun j => decide (dY j % 2 = 1)) BY corY
            (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 → False) ∧
    (∀ (j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0) ∧
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite) := by
  intro K deg uX uZ Xt Wdeg stride ex L HY exY sRam aExp τY_slice vY₀
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hexY_fib : ∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite :=
    hfibs.2.2.2.2.2
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  let Dmax : ℕ := (Finset.univ : Finset (Fin nY)).sup dY
  have hdd_lb_of_prod := slice_bulk_blowup_product_bound X I r hr codimension g cY dY hcY BY corY hInY
  have hτY_slice_supp : ∀ l' u, l'.1 ∉ Wdeg → τY_slice l' u = 0 := fun l' u hl => by
    dsimp only [τY_slice]; exact ite_eq_right fun h => hl h.1
  have hrepr := (slice_bulk_ramified_repr X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt).1
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbXt ampleW
  have hinit := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbXt ampleW
  let sliceDeg : K → ℤ := Sum.elim (fun a => (a.1 : ℤ))
    (fun a => (a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2)
  let sliceDegNat : K → ℕ := Sum.elim (fun a => a.1) (fun a => 2 * a.2.1.val + a.1 + 2)
  let monoW (l' : Λ) (u : K →₀ ℕ) : ℤ :=
    lat.1.2.2.2 l' + u.sum fun α e => (e : ℤ) * (2 - sliceDeg α)
  let Nbound (l' : Λ) (u : K →₀ ℕ) : ℕ :=
    ∑ j : K, Int.natAbs ((stride : ℤ) * (monoW l' u - (2 - sliceDeg j)))
  have hτY_slice_origin : ∀ k : ℤ, τY_slice (0, k) 0 = 0 := fun k => by
    refine bXt.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    change bXt.repr (τY_slice ((0 : Wdeg).val, k) 0) i = 0
    rw [← hrepr i 0 0 k, hinit.1 i, HahnSeries.coeff_zero, ite_self]
  have hτY_slice_abs : ∀ (l' : Λ) (u : K →₀ ℕ) (k : ℤ),
      τY_slice (l', k) u ≠ 0 →
      l' ∈ Wdeg ∧ (l', u) ≠ 0 ∧ -((Nbound l' u : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l' u : ℕ) : ℤ) := by
    intro l' u k hne
    have hl : l' ∈ Wdeg := by by_contra h; exact hne (hτY_slice_supp _ _ h)
    have hnz : (l', u) ≠ 0 := fun h0 => by
      have hl0 : l' = 0 := congrArg Prod.fst h0
      have hu0 : u = 0 := congrArg Prod.snd h0
      exact hne (by rw [hl0, hu0]; exact hτY_slice_origin k)
    have hex_i : ∃ i : K, bXt.repr (τY_slice (l', k) u) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (bXt.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := hex_i
    rw [← hrepr i ⟨l', hl⟩ u k] at hi
    have hdiv : (stride : ℤ) ∣ k := by by_contra h; exact hi (ite_eq_right h)
    rw [ite_eq_left hdiv] at hi
    have hdeg_eq : lat.1.2.2.2 l' - 2 * (k / stride) + u.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) =
        2 - sliceDeg i := by
      by_contra hne'; exact hi (hhom.1 i ⟨l', hl⟩ u (k / stride) hne')
    have h2k : 2 * k = (stride : ℤ) * (monoW l' u - (2 - sliceDeg i)) := by
      have h2j : 2 * (k / stride) = monoW l' u - (2 - sliceDeg i) := by dsimp only [monoW]; linarith
      calc 2 * k = 2 * ((stride : ℤ) * (k / stride)) := by rw [Int.mul_ediv_cancel' hdiv]
        _ = (stride : ℤ) * (2 * (k / stride)) := by ring
        _ = (stride : ℤ) * (monoW l' u - (2 - sliceDeg i)) := by rw [h2j]
    have hle : Int.natAbs ((stride : ℤ) * (monoW l' u - (2 - sliceDeg i))) ≤
        ∑ j : K, Int.natAbs ((stride : ℤ) * (monoW l' u - (2 - sliceDeg j))) :=
      Finset.single_le_sum (f := fun j : K => Int.natAbs ((stride : ℤ) * (monoW l' u - (2 - sliceDeg j))))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have habs : Int.natAbs (2 * k) ≤ Nbound l' u := by rw [h2k]; dsimp only [Nbound]; omega
    refine ⟨hl, hnz, ?_, ?_⟩
    · rcases Int.natAbs_eq (2 * k) with h | h <;> omega
    · rcases Int.natAbs_eq (2 * k) with h | h <;> omega
  have hlat_even : ∀ q : Λ, Even (lat.1.2.2.2 q) := fun q => by
    obtain ⟨c, hc⟩ : ∃ c : ℤ,
        lat.1.2.2.2 q = 2 * c + 4 * q.2 0 + 2 * (r : ℤ) * q.2 1 + 2 * q.2 2 := ⟨_, rfl⟩
    exact ⟨c + 2 * q.2 0 + (r : ℤ) * q.2 1 + q.2 2, by rw [hc]; ring⟩
  have hτY_slice_par : ∀ l' u q, (τY_slice l' u) q ≠ 0 →
      (Odd q ↔ Odd (u.sum fun i e => (e : ℤ) * deg i)) := by
    intro l' u q hq
    have hl : l'.1 ∈ Wdeg := by by_contra h; exact hq (by rw [hτY_slice_supp l' u h]; rfl)
    have hex_i : ∃ i : K, bXt.repr (τY_slice l' u) i ≠ 0 ∧ sliceDegNat i = q := by
      have hdecomp := (bXt.sum_repr (τY_slice l' u)).symm
      rw [hdecomp, DFinsupp.finsetSum_apply] at hq
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [DirectSum.smul_apply] at hi
      have hne1 : bXt.repr (τY_slice l' u) i ≠ 0 := left_ne_zero_of_smul hi
      have hne2 : (bXt i) q ≠ 0 := right_ne_zero_of_smul hi
      have hq_eq : q = sliceDegNat i := by
        by_contra hne_q; apply hne2; rw [hbXt i]
        exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ i q hne_q
      exact ⟨i, hne1, hq_eq.symm⟩
    obtain ⟨i, hi, rfl⟩ := hex_i
    rw [show l' = (l'.1, l'.2) from Prod.eta l', ← hrepr i ⟨l'.1, hl⟩ u l'.2] at hi
    have hdiv : (stride : ℤ) ∣ l'.2 := by by_contra h; exact hi (ite_eq_right h)
    rw [ite_eq_left hdiv] at hi
    have hdeg_eq : lat.1.2.2.2 l'.1 - 2 * (l'.2 / stride) +
        u.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) = 2 - sliceDeg i := by
      by_contra hne'; exact hi (hhom.1 i ⟨l'.1, hl⟩ u (l'.2 / stride) hne')
    have hmod := congrArg (fun z : ℤ => (z : ZMod 2)) hdeg_eq
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hadd0 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    have hlat0 : ((lat.1.2.2.2 l'.1 : ℤ) : ZMod 2) = 0 := by
      obtain ⟨k, hk⟩ := hlat_even l'.1
      rw [hk, Int.cast_add, hadd0]
    have hslice_eq : ∀ α : K, ((sliceDeg α : ℤ) : ZMod 2) = ((deg α : ℤ) : ZMod 2) := fun α => by
      cases α with
      | inl a => rfl
      | inr a =>
        change (((a.1 : ℤ) + 2 * (a.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = ((a.1 : ℤ) : ZMod 2)
        push_cast; rw [h2z]; ring
    have hsum_mod : ((u.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) : ℤ) : ZMod 2) =
        ((u.sum (fun α e => (e : ℤ) * deg α) : ℤ) : ZMod 2) := by
      simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
        h2z, zero_sub, hslice_eq, hneg]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h2z, zero_mul, sub_zero,
      zero_sub, zero_add, hlat0, hsum_mod, hslice_eq, hneg] at hmod
    have hdi : ((sliceDegNat i : ℕ) : ZMod 2) = ((deg i : ℤ) : ZMod 2) := by
      cases i with
      | inl a => exact (Int.cast_natCast a.1).symm
      | inr a =>
        change ((2 * a.2.1.val + a.1 + 2 : ℕ) : ZMod 2) = ((a.1 : ℤ) : ZMod 2)
        push_cast; rw [h2z]; ring
    rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd, hmod, hdi]
  have hlist_sum11 : ∀ ys : List (L × (K →₀ ℕ)), ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.fst_add, Prod.fst_add, ih]
  have hlist_sum2 : ∀ ys : List (L × (K →₀ ℕ)), ys.sum.2 = (ys.map fun y => y.2).sum := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.snd_add, ih]
  have hlist_pair : ∀ ys : List (L × (K →₀ ℕ)),
      (ys.map fun y => (y.1.1, y.2)).sum = ((ys.map fun y => y.1.1).sum, (ys.map fun y => y.2).sum) := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; rfl
  have hlist_ρ : ∀ ys : List (L × (K →₀ ℕ)),
      ρ (ys.map fun y => (y.1.1, y.2)).sum = (ys.map fun y => ρ (y.1.1, y.2)).sum := by
    intro ys; induction ys with
    | nil => simp
    | cons y ys ih => rw [List.map_cons, List.sum_cons, map_add, List.map_cons, List.sum_cons, ih]
  have hlistFin_gen : ∀ (Yfin : Finset (L × (K →₀ ℕ))) (M : ℕ),
      {ys : List (L × (K →₀ ℕ)) | ys.length ≤ M ∧ ∀ y ∈ ys, y ∈ Yfin}.Finite := by
    intro Yfin M
    induction M with
    | zero =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ)))).subset fun ys hys => ?_
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hys.1))
    | succ M ih =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ))) |>.union
        (((Yfin.finite_toSet).prod ih).image fun p => p.1 :: p.2)).subset fun ys hys => ?_
      cases ys with
      | nil => exact Or.inl rfl
      | cons y ys =>
        exact Or.inr ⟨(y, ys), ⟨hys.2 y (List.mem_cons_self ..),
          ⟨Nat.le_of_succ_le_succ hys.1, fun z hz => hys.2 z (List.mem_cons_of_mem y hz)⟩⟩, rfl⟩
  have hfin_MY_slice : ∀ a l' m',
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l', m') ∧
        τY_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0}.Finite := by
    intro a l' m'
    let Btot : ℝ := ρ (l'.1, m' + Finsupp.single a 1)
    let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
    let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
    let M0 : ℕ := if hne : Fnz.Nonempty then
      Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
    let Yfin : Finset (L × (K →₀ ℕ)) :=
      Fnz.biUnion fun q =>
        (Finset.Icc (-((Nbound q.1 q.2 : ℕ) : ℤ)) ((Nbound q.1 q.2 : ℕ) : ℤ)).image fun k' =>
          ((q.1, k'), q.2)
    let Φfin : Finset (L × (K →₀ ℕ)) :=
      Yfin.image fun q => (q.1, q.2 - Finsupp.single a 1)
    refine (((Φfin.finite_toSet).prod (hlistFin_gen Yfin M0)).biUnion fun q _ =>
      (hexY_fib (l' - q.1.1 - q.2.sum.1)).image fun dd => (dd, q.1, q.2)).subset ?_
    rintro ⟨dd, φ, Λ₁⟩ ⟨hsum, hφ, hΛ⟩
    have hφA := hτY_slice_abs φ.1.1 (φ.2 + Finsupp.single a 1) φ.1.2 hφ
    have hΛA : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg ∧ (y.1.1, y.2) ≠ 0 ∧
        -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2 ∧ y.1.2 ≤ ((Nbound y.1.1 y.2 : ℕ) : ℤ) :=
      fun y hy => hτY_slice_abs y.1.1 y.2 y.1.2 (hΛ y hy)
    have hρ_sum : ρ ((exY dd).1, 0) + ρ (φ.1.1, φ.2 + Finsupp.single a 1) +
        (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
      have h1 : (exY dd).1 + φ.1.1 + (Λ₁.map fun y => y.1.1).sum = l'.1 := by
        have h := congrArg (fun x : L × (K →₀ ℕ) => x.1.1) hsum
        change (exY dd).1 + φ.1.1 + Λ₁.sum.1.1 = l'.1 at h
        rwa [hlist_sum11] at h
      have h2 : (φ.2 + Finsupp.single a 1) + (Λ₁.map fun y => y.2).sum = m' + Finsupp.single a 1 := by
        have h := congrArg Prod.snd hsum
        change 0 + φ.2 + Λ₁.sum.2 = m' at h
        rw [zero_add, hlist_sum2] at h; rw [← h]; abel
      have hadd_p : ((exY dd).1, (0 : K →₀ ℕ)) + (φ.1.1, φ.2 + Finsupp.single a 1) +
          (Λ₁.map fun y => (y.1.1, y.2)).sum = (l'.1, m' + Finsupp.single a 1) := by
        rw [hlist_pair]; exact Prod.ext h1 (by simpa using h2)
      dsimp only [Btot]; rw [← hadd_p, map_add, map_add, hlist_ρ]
    have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hρnn _ _ (hΛA y hy).1
    have hφ_Fnz : (φ.1.1, φ.2 + Finsupp.single a 1) ∈ Fnz := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨hφA.1, by have h1 := hρnn (exY dd).1 0 (hexY_mem dd); linarith⟩, hφA.2.1⟩
    have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have h1 := hρnn (exY dd).1 0 (hexY_mem dd)
        have h2 := hρnn φ.1.1 (φ.2 + Finsupp.single a 1) hφA.1
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hρnn z.1.1 z.2 (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
    have hlen : Λ₁.length ≤ M0 := by
      have hne : Fnz.Nonempty := ⟨_, hφ_Fnz⟩
      let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
      have hε_pos : 0 < ε := by
        obtain ⟨q, hq, hqe⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
        dsimp only [ε]; rw [← hqe]
        have hqF := Finset.mem_filter.mp hq
        exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
          (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
      have hsum_ge : (Λ₁.length : ℝ) * ε ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum := by
        have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
            (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
          intro ys; induction ys with
          | nil => intro _; simp
          | cons y ys ih =>
            intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
              List.map_cons, List.sum_cons]
            have h1 : ε ≤ ρ (y.1.1, y.2) :=
              Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
            have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
            linarith
        exact haux Λ₁ hΛ_Fnz
      have hle_B : (Λ₁.length : ℝ) * ε ≤ Btot := by
        have h1 := hρnn (exY dd).1 0 (hexY_mem dd)
        have h2 := hρnn φ.1.1 (φ.2 + Finsupp.single a 1) hφA.1
        linarith
      dsimp only [M0]; rw [dite_eq_left hne]
      have hnat : Λ₁.length ≤ Nat.floor (Btot / ε) := Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B)
      dsimp only [ε] at hnat; omega
    refine Set.mem_iUnion₂.mpr ⟨(φ, Λ₁), Set.mem_prod.mpr ⟨?_, ⟨hlen, fun y hy => ?_⟩⟩, dd, ?_, rfl⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(φ.1, φ.2 + Finsupp.single a 1),
        Finset.mem_biUnion.mpr ⟨(φ.1.1, φ.2 + Finsupp.single a 1), hφ_Fnz,
          Finset.mem_image.mpr ⟨φ.1.2, Finset.mem_Icc.mpr ⟨hφA.2.2.1, hφA.2.2.2⟩, rfl⟩⟩,
        Prod.ext rfl (add_tsub_cancel_right _ _)⟩)
    · exact Finset.mem_biUnion.mpr ⟨(y.1.1, y.2), hΛ_Fnz y hy,
        Finset.mem_image.mpr ⟨y.1.2, Finset.mem_Icc.mpr ⟨(hΛA y hy).2.2.1, (hΛA y hy).2.2.2⟩, rfl⟩⟩
    · have hL := congrArg Prod.fst hsum
      change exY dd + φ.1 + Λ₁.sum.1 = l' at hL; rw [← hL]; abel; rfl
  have hlow_MY_slice := slice_bulk_blowup_lower_bound Wdeg lat.1.2.2.2 ρ hρnn hρpos hρfin
    Xt cY dY BY corY (r : ℤ) Dmax exY hexY_mem Nbound hdd_lb_of_prod τY_slice
    (fun l' u k hne => let h := hτY_slice_abs l' u k hne; ⟨h.1, h.2.1, h.2.2.1⟩)
  have hfin_vY_base : ∀ (j : K) (l' : L) (m' : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        vY₀ j s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τY_slice y.1 y.2 ≠ 0) ∧
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l', m')}.Finite := by
    intro j l' m'
    let Btot : ℝ := ρ (l'.1, m')
    let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
    let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
    let M0 : ℕ := if hne : Fnz.Nonempty then
      Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
    let Yfin : Finset (L × (K →₀ ℕ)) :=
      Fnz.biUnion fun q =>
        (Finset.Icc (-((Nbound q.1 q.2 : ℕ) : ℤ)) ((Nbound q.1 q.2 : ℕ) : ℤ)).image fun k' =>
          ((q.1, k'), q.2)
    let Xfin : Finset (L × (K →₀ ℕ)) :=
      Fset.biUnion fun q =>
        if hq : q.1 ∈ Wdeg then
          let bnd := hA_bounds j ⟨q.1, hq⟩ q.2
          (Finset.Icc bnd.choose bnd.choose_spec.choose).image fun k' => ((q.1, k'), q.2)
        else ∅
    refine (((Xfin.finite_toSet).prod (hlistFin_gen Yfin M0)).biUnion fun q _ =>
      (hexY_fib (l' - q.1.1 - q.2.sum.1)).image fun dd => (dd, q.1, q.2)).subset ?_
    rintro ⟨dd, ψ, Λ₁⟩ ⟨hψ, hΛ, hsum⟩
    have hψ_mem : ψ.1.1 ∈ Wdeg := by by_contra h; exact hψ (dite_eq_right h)
    have hψA : A j ⟨ψ.1.1, hψ_mem⟩ ψ.2 ψ.1.2 ≠ 0 := by
      dsimp only [vY₀] at hψ; rwa [dite_eq_left hψ_mem] at hψ
    have hΛA : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg ∧ (y.1.1, y.2) ≠ 0 ∧
        -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2 ∧ y.1.2 ≤ ((Nbound y.1.1 y.2 : ℕ) : ℤ) :=
      fun y hy => hτY_slice_abs y.1.1 y.2 y.1.2 (hΛ y hy)
    have hρ_sum : ρ ((exY dd).1, 0) + ρ (ψ.1.1, ψ.2) +
        (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
      have h1 : (exY dd).1 + ψ.1.1 + (Λ₁.map fun y => y.1.1).sum = l'.1 := by
        have h := congrArg (fun x : L × (K →₀ ℕ) => x.1.1) hsum
        change (exY dd).1 + ψ.1.1 + Λ₁.sum.1.1 = l'.1 at h
        rwa [hlist_sum11] at h
      have h2 : ψ.2 + (Λ₁.map fun y => y.2).sum = m' := by
        have h := congrArg Prod.snd hsum
        change 0 + ψ.2 + Λ₁.sum.2 = m' at h
        rwa [zero_add, hlist_sum2] at h
      have hadd_p : ((exY dd).1, (0 : K →₀ ℕ)) + (ψ.1.1, ψ.2) +
          (Λ₁.map fun y => (y.1.1, y.2)).sum = (l'.1, m') := by
        rw [hlist_pair]; exact Prod.ext h1 (by simpa using h2)
      dsimp only [Btot]; rw [← hadd_p, map_add, map_add, hlist_ρ]
    have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hρnn _ _ (hΛA y hy).1
    have hψ_F : (ψ.1.1, ψ.2) ∈ Fset :=
      (Set.Finite.mem_toFinset _).mpr ⟨hψ_mem, by have h1 := hρnn (exY dd).1 0 (hexY_mem dd); linarith⟩
    have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have h1 := hρnn (exY dd).1 0 (hexY_mem dd); have h2 := hρnn ψ.1.1 ψ.2 hψ_mem
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hρnn z.1.1 z.2 (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
    have hlen : Λ₁.length ≤ M0 := by
      cases Λ₁ with
      | nil => exact Nat.zero_le _
      | cons y₀ rest =>
        have hne : Fnz.Nonempty := ⟨_, hΛ_Fnz y₀ (List.mem_cons_self ..)⟩
        let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
        have hε_pos : 0 < ε := by
          obtain ⟨q, hq, hqe⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
          dsimp only [ε]; rw [← hqe]
          have hqF := Finset.mem_filter.mp hq
          exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
            (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
        have hsum_ge : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤
            ((y₀ :: rest).map fun y => ρ (y.1.1, y.2)).sum := by
          have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
              (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
            intro ys; induction ys with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                List.map_cons, List.sum_cons]
              have h1 : ε ≤ ρ (y.1.1, y.2) :=
                Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
              have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
              linarith
          exact haux (y₀ :: rest) hΛ_Fnz
        have hle_B : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤ Btot := by
          have h1 := hρnn (exY dd).1 0 (hexY_mem dd); have h2 := hρnn ψ.1.1 ψ.2 hψ_mem; linarith
        dsimp only [M0]; rw [dite_eq_left hne]
        have hnat : (y₀ :: rest).length ≤ Nat.floor (Btot / ε) :=
          Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B)
        dsimp only [ε] at hnat; omega
    refine Set.mem_iUnion₂.mpr ⟨(ψ, Λ₁), Set.mem_prod.mpr ⟨?_, ⟨hlen, fun y hy => ?_⟩⟩, dd, ?_, rfl⟩
    · refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(ψ.1.1, ψ.2), hψ_F, ?_⟩)
      rw [dite_eq_left hψ_mem]
      have hbnd := (hA_bounds j ⟨ψ.1.1, hψ_mem⟩ ψ.2).choose_spec.choose_spec ψ.1.2 hψA
      exact Finset.mem_image.mpr ⟨ψ.1.2, Finset.mem_Icc.mpr hbnd, rfl⟩
    · exact Finset.mem_biUnion.mpr ⟨(y.1.1, y.2), hΛ_Fnz y hy,
        Finset.mem_image.mpr ⟨y.1.2, Finset.mem_Icc.mpr ⟨(hΛA y hy).2.2.1, (hΛA y hy).2.2.2⟩, rfl⟩⟩
    · have hL := congrArg Prod.fst hsum
      change exY dd + ψ.1 + Λ₁.sum.1 = l' at hL; rw [← hL]; abel; rfl
  exact ⟨⟨Nbound, hτY_slice_abs⟩, hτY_slice_par, hfin_MY_slice, hlow_MY_slice, hfin_vY_base⟩

/-- Decomposition finiteness and `bulkProdOrd`-gated divisor Laurent lower bounds for
`divisorLetterFamily wt ξY τY_slice`, given the `Nbound` support bound for `τY_slice`. -/
theorem comparison_divisor_blowup_div_bounds
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    {K : Type} [Fintype K] [LinearOrder K]
    {nY : ℕ} (cY : Module.Basis (Fin nY) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (dY : Fin nY → ℕ) (hcY : ∀ o, ∃ x, cY o = DirectSum.of _ (dY o) x)
    (BY : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (corY : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hInY : OrdinaryFundamentalSolutionInputs (smoothCenterBlowupVariety X I r hr codimension) BY corY)
    (τ : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → (K →₀ ℕ) →
      OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ)
    (hτ_abs : ∀ l' u k, τ (l', k) u ≠ 0 →
      l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∧
      (l', u) ≠ 0 ∧ -((Nbound l' u : ℕ) : ℤ) ≤ k ∧ k ≤ ((Nbound l' u : ℕ) : ℤ))
    (wt : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) →+ ℂ)
    (ξY : OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ) :
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    (∀ (o α : Fin nY) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Xt.structureMap)
          (φ : L × (K →₀ ℕ)) (Λ₁ : List (L × (K →₀ ℕ)))
          (P₁ : Fin nY →₀ ℕ) (i₀ : Fin nY),
          (exY dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          divisorLetterFamily wt ξY τ φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) →
          cY.repr (bulkProdOrd Xt cY (fun j => decide (dY j % 2 = 1)) BY corY
            (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 → False) ∧
    (∀ (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) |
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        divisorLetterFamily wt ξY τ s.2.1.1 s.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0}.Finite) := by
  intro Xt Wdeg stride ex L exY
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have hfibs := slice_bulk_exponent_fibers X I r hr codimension g
  have hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg := hfibs.2.2.1
  have hexY_fib : ∀ x : L, {dd : effectiveNumericalCurveClasses Xt.structureMap | exY dd = x}.Finite :=
    hfibs.2.2.2.2.2
  obtain ⟨ρ, hρnn, hρpos, hρfin⟩ := slice_bulk_positive_energy X I r hr codimension g ampleW K
  let Dmax : ℕ := (Finset.univ : Finset (Fin nY)).sup dY
  have hdd_lb_of_prod := slice_bulk_blowup_product_bound X I r hr codimension g cY dY hcY BY corY hInY
  have hlist_sum11 : ∀ ys : List (L × (K →₀ ℕ)), ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.fst_add, Prod.fst_add, ih]
  have hlist_sum12 : ∀ ys : List (L × (K →₀ ℕ)), ys.sum.1.2 = (ys.map fun y => y.1.2).sum := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, ih]
  have hlist_sum2 : ∀ ys : List (L × (K →₀ ℕ)), ys.sum.2 = (ys.map fun y => y.2).sum := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Prod.snd_add, ih]
  have hlist_pair : ∀ ys : List (L × (K →₀ ℕ)),
      (ys.map fun y => (y.1.1, y.2)).sum = ((ys.map fun y => y.1.1).sum, (ys.map fun y => y.2).sum) := by
    intro ys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; rfl
  have hlist_ρ : ∀ ys : List (L × (K →₀ ℕ)),
      ρ (ys.map fun y => (y.1.1, y.2)).sum = (ys.map fun y => ρ (y.1.1, y.2)).sum := by
    intro ys; induction ys with
    | nil => simp
    | cons y ys ih => rw [List.map_cons, List.sum_cons, map_add, List.map_cons, List.sum_cons, ih]
  have hlistFin_gen : ∀ (Yfin : Finset (L × (K →₀ ℕ))) (M : ℕ),
      {ys : List (L × (K →₀ ℕ)) | ys.length ≤ M ∧ ∀ y ∈ ys, y ∈ Yfin}.Finite := by
    intro Yfin M
    induction M with
    | zero =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ)))).subset fun ys hys => ?_
      exact Set.mem_singleton_iff.mpr (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hys.1))
    | succ M ih =>
      refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ))) |>.union
        (((Yfin.finite_toSet).prod ih).image fun p => p.1 :: p.2)).subset fun ys hys => ?_
      cases ys with
      | nil => exact Or.inl rfl
      | cons y ys =>
        exact Or.inr ⟨(y, ys), ⟨hys.2 y (List.mem_cons_self ..),
          ⟨Nat.le_of_succ_le_succ hys.1, fun z hz => hys.2 z (List.mem_cons_of_mem y hz)⟩⟩, rfl⟩
  constructor
  · intro o α d u
    let Btot : ℝ := ρ (d.val, u)
    let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
    let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
    let Bmax : ℕ := Fset.sup fun q => Nbound q.1 q.2
    let Wmin : ℤ := if hne : Fset.Nonempty then
      (Fset.image fun q => lat.1.2.2.2 q.1).min' (Finset.image_nonempty.mpr hne) else 0
    let M0 : ℕ := if hne : Fnz.Nonempty then
      Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
    let Kdd : ℤ := min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ)))
    refine ⟨Kdd - (((M0 + 1 : ℕ) : ℤ) * (Bmax : ℤ)),
      fun k hk dd φ Λ₁ P₁ i₀ hsum hlen hφ hΛ hrep => ?_⟩
    have hφ_cases : φ = 0 ∨ τ φ.1 φ.2 ≠ 0 := by
      by_cases h0 : φ = 0
      · exact Or.inl h0
      · refine Or.inr fun hτ0 => hφ ?_
        rw [divisorLetterFamily_def, hτ0, smul_zero, zero_add, ite_eq_right h0]
    have hφ_mem : φ.1.1 ∈ Wdeg := by
      rcases hφ_cases with rfl | hτne
      · exact Wdeg.zero_mem
      · exact (hτ_abs φ.1.1 φ.2 φ.1.2 hτne).1
    have hΛA : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg ∧ (y.1.1, y.2) ≠ 0 ∧ -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2 :=
      fun y hy => let h := hτ_abs y.1.1 y.2 y.1.2 (hΛ y hy); ⟨h.1, h.2.1, h.2.2.1⟩
    have hsum1 : (exY dd).1 + φ.1.1 + (Λ₁.map fun y => y.1.1).sum = d.val := by
      have h := congrArg (fun x : L × (K →₀ ℕ) => x.1.1) hsum
      change (exY dd).1 + φ.1.1 + Λ₁.sum.1.1 = d.val at h; rwa [hlist_sum11] at h
    have hsum2 : (exY dd).2 + φ.1.2 + (Λ₁.map fun y => y.1.2).sum = k := by
      have h := congrArg (fun x : L × (K →₀ ℕ) => x.1.2) hsum
      change (exY dd).2 + φ.1.2 + Λ₁.sum.1.2 = k at h; rwa [hlist_sum12] at h
    have hsumM : φ.2 + (Λ₁.map fun y => y.2).sum = u := by
      have h := congrArg Prod.snd hsum
      change 0 + φ.2 + Λ₁.sum.2 = u at h; rwa [zero_add, hlist_sum2] at h
    have hρ_sum : ρ ((exY dd).1, 0) + ρ (φ.1.1, φ.2) +
        (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
      have hadd_p : ((exY dd).1, (0 : K →₀ ℕ)) + (φ.1.1, φ.2) +
          (Λ₁.map fun y => (y.1.1, y.2)).sum = (d.val, u) := by
        rw [hlist_pair]; exact Prod.ext hsum1 (by simpa using hsumM)
      dsimp only [Btot]; rw [← hadd_p, map_add, map_add, hlist_ρ]
    have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hρnn _ _ (hΛA y hy).1
    have hφnn := hρnn φ.1.1 φ.2 hφ_mem
    have hddnn := hρnn (exY dd).1 0 (hexY_mem dd)
    have hdd_F : ((exY dd).1, (0 : K →₀ ℕ)) ∈ Fset :=
      (Set.Finite.mem_toFinset _).mpr ⟨hexY_mem dd, by linarith⟩
    have hφ_F : (φ.1.1, φ.2) ∈ Fset :=
      (Set.Finite.mem_toFinset _).mpr ⟨hφ_mem, by linarith⟩
    have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hρnn _ _ (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
    have hlen_M0 : Λ₁.length ≤ M0 := by
      cases Λ₁ with
      | nil => exact Nat.zero_le _
      | cons y₀ rest =>
        have hne : Fnz.Nonempty := ⟨_, hΛ_Fnz y₀ (List.mem_cons_self ..)⟩
        let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
        have hε_pos : 0 < ε := by
          obtain ⟨q, hq, hqe⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
          dsimp only [ε]; rw [← hqe]
          have hqF := Finset.mem_filter.mp hq
          exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
            (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
        have hsum_ge : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤
            ((y₀ :: rest).map fun y => ρ (y.1.1, y.2)).sum := by
          have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
              (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
            intro ys; induction ys with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                List.map_cons, List.sum_cons]
              have h1 : ε ≤ ρ (y.1.1, y.2) :=
                Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
              have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
              linarith
          exact haux (y₀ :: rest) hΛ_Fnz
        have hle_B : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤ Btot := by linarith
        dsimp only [M0]; rw [dite_eq_left hne]
        have hnat : (y₀ :: rest).length ≤ Nat.floor (Btot / ε) :=
          Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B)
        dsimp only [ε] at hnat; omega
    have hWmin_le : Wmin ≤ lat.1.2.2.2 (exY dd).1 := by
      have hneF : Fset.Nonempty := ⟨_, hdd_F⟩
      dsimp only [Wmin]; rw [dite_eq_left hneF]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hdd_F, rfl⟩)
    have hdd_k_mul : Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ)) ≤
        (exY dd).2 * (if Even (r : ℤ) then (2 : ℤ) else 1) :=
      hdd_lb_of_prod dd P₁ i₀ α o Wmin M0 hWmin_le (hlen.le.trans hlen_M0) hrep
    have hdd_k_ge : Kdd ≤ (exY dd).2 := by
      dsimp only [Kdd]
      by_cases he : Even (r : ℤ)
      · rw [ite_eq_left he] at hdd_k_mul
        have hle0 : min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ))) ≤ 0 := min_le_left _ _
        have hleW : min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ))) ≤
            Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ)) := min_le_right _ _
        omega
      · rw [ite_eq_right he, mul_one] at hdd_k_mul
        exact le_trans (min_le_right _ _) hdd_k_mul
    have hφ_k_ge : -(Bmax : ℤ) ≤ φ.1.2 := by
      rcases hφ_cases with rfl | hτne
      · change -(Bmax : ℤ) ≤ 0; omega
      · have hlb := (hτ_abs φ.1.1 φ.2 φ.1.2 hτne).2.2.1
        have hb : Nbound φ.1.1 φ.2 ≤ Bmax := Finset.le_sup (f := fun q => Nbound q.1 q.2) hφ_F
        omega
    have hΛ_k_ge : -((Λ₁.length : ℤ) * (Bmax : ℤ)) ≤ (Λ₁.map fun y => y.1.2).sum := by
      have haux : ∀ ys : List (L × (K →₀ ℕ)),
          (∀ y ∈ ys, (y.1.1, y.2) ∈ Fset ∧ -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2) →
          -((ys.length : ℤ) * (Bmax : ℤ)) ≤ (ys.map fun y => y.1.2).sum := by
        intro ys; induction ys with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hall
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have h1 := hall y (List.mem_cons_self ..)
          have hb : Nbound y.1.1 y.2 ≤ Bmax := Finset.le_sup (f := fun q => Nbound q.1 q.2) h1.1
          have ih' := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
          linarith
      exact haux Λ₁ fun y hy => ⟨(Finset.mem_filter.mp (hΛ_Fnz y hy)).1, (hΛA y hy).2.2⟩
    have hmul_le : (Λ₁.length : ℤ) * (Bmax : ℤ) ≤ (M0 : ℤ) * (Bmax : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_M0) (Int.natCast_nonneg Bmax)
    rw [← hsum2] at hk; push_cast at hk; linarith
  · intro l' m'
    let Btot : ℝ := ρ (l'.1, m')
    let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
    let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
    let M0 : ℕ := if hne : Fnz.Nonempty then
      Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
    let Yfin : Finset (L × (K →₀ ℕ)) :=
      Fnz.biUnion fun q =>
        (Finset.Icc (-((Nbound q.1 q.2 : ℕ) : ℤ)) ((Nbound q.1 q.2 : ℕ) : ℤ)).image fun k' =>
          ((q.1, k'), q.2)
    let Φfin : Finset (L × (K →₀ ℕ)) := insert 0 Yfin
    refine (((Φfin.finite_toSet).prod (hlistFin_gen Yfin M0)).biUnion fun q _ =>
      (hexY_fib (l' - q.1.1 - q.2.sum.1)).image fun dd => (dd, q.1, q.2)).subset ?_
    rintro ⟨dd, φ, Λ₁⟩ ⟨hsum, hφ, hΛ⟩
    have hφ_cases : φ = 0 ∨ τ φ.1 φ.2 ≠ 0 := by
      by_cases h0 : φ = 0
      · exact Or.inl h0
      · refine Or.inr fun hτ0 => hφ ?_
        rw [divisorLetterFamily_def, hτ0, smul_zero, zero_add, ite_eq_right h0]
    have hφ_mem : φ.1.1 ∈ Wdeg := by
      rcases hφ_cases with rfl | hτne
      · exact Wdeg.zero_mem
      · exact (hτ_abs φ.1.1 φ.2 φ.1.2 hτne).1
    have hΛA : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg ∧ (y.1.1, y.2) ≠ 0 ∧
        -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2 ∧ y.1.2 ≤ ((Nbound y.1.1 y.2 : ℕ) : ℤ) :=
      fun y hy => hτ_abs y.1.1 y.2 y.1.2 (hΛ y hy)
    have hρ_sum : ρ ((exY dd).1, 0) + ρ (φ.1.1, φ.2) +
        (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
      have h1 : (exY dd).1 + φ.1.1 + (Λ₁.map fun y => y.1.1).sum = l'.1 := by
        have h := congrArg (fun x : L × (K →₀ ℕ) => x.1.1) hsum
        change (exY dd).1 + φ.1.1 + Λ₁.sum.1.1 = l'.1 at h; rwa [hlist_sum11] at h
      have h2 : φ.2 + (Λ₁.map fun y => y.2).sum = m' := by
        have h := congrArg Prod.snd hsum
        change 0 + φ.2 + Λ₁.sum.2 = m' at h; rwa [zero_add, hlist_sum2] at h
      have hadd_p : ((exY dd).1, (0 : K →₀ ℕ)) + (φ.1.1, φ.2) +
          (Λ₁.map fun y => (y.1.1, y.2)).sum = (l'.1, m') := by
        rw [hlist_pair]; exact Prod.ext h1 (by simpa using h2)
      dsimp only [Btot]; rw [← hadd_p, map_add, map_add, hlist_ρ]
    have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hρnn _ _ (hΛA y hy).1
    have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy => Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have h1 := hρnn (exY dd).1 0 (hexY_mem dd); have h2 := hρnn φ.1.1 φ.2 hφ_mem
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hρnn z.1.1 z.2 (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
    have hlen : Λ₁.length ≤ M0 := by
      cases Λ₁ with
      | nil => exact Nat.zero_le _
      | cons y₀ rest =>
        have hne : Fnz.Nonempty := ⟨_, hΛ_Fnz y₀ (List.mem_cons_self ..)⟩
        let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
        have hε_pos : 0 < ε := by
          obtain ⟨q, hq, hqe⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
          dsimp only [ε]; rw [← hqe]
          have hqF := Finset.mem_filter.mp hq
          exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
            (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
        have hsum_ge : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤
            ((y₀ :: rest).map fun y => ρ (y.1.1, y.2)).sum := by
          have haux : ∀ ys : List (L × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
              (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
            intro ys; induction ys with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
                List.map_cons, List.sum_cons]
              have h1 : ε ≤ ρ (y.1.1, y.2) :=
                Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
              have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
              linarith
          exact haux (y₀ :: rest) hΛ_Fnz
        have hle_B : (((y₀ :: rest).length : ℕ) : ℝ) * ε ≤ Btot := by
          have h1 := hρnn (exY dd).1 0 (hexY_mem dd); have h2 := hρnn φ.1.1 φ.2 hφ_mem; linarith
        dsimp only [M0]; rw [dite_eq_left hne]
        have hnat : (y₀ :: rest).length ≤ Nat.floor (Btot / ε) :=
          Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B)
        dsimp only [ε] at hnat; omega
    refine Set.mem_iUnion₂.mpr ⟨(φ, Λ₁), Set.mem_prod.mpr ⟨?_, ⟨hlen, fun y hy => ?_⟩⟩, dd, ?_, rfl⟩
    · refine Finset.mem_coe.mpr ?_
      rcases hφ_cases with rfl | hτne
      · exact Finset.mem_insert_self 0 Yfin
      · have hφA := hτ_abs φ.1.1 φ.2 φ.1.2 hτne
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(φ.1.1, φ.2),
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hφA.1, by
            have h1 := hρnn (exY dd).1 0 (hexY_mem dd); linarith⟩, hφA.2.1⟩,
          Finset.mem_image.mpr ⟨φ.1.2, Finset.mem_Icc.mpr ⟨hφA.2.2.1, hφA.2.2.2⟩, rfl⟩⟩)
    · exact Finset.mem_biUnion.mpr ⟨(y.1.1, y.2), hΛ_Fnz y hy,
        Finset.mem_image.mpr ⟨y.1.2, Finset.mem_Icc.mpr ⟨(hΛA y hy).2.2.1, (hΛA y hy).2.2.2⟩, rfl⟩⟩
    · have hL := congrArg Prod.fst hsum
      change exY dd + φ.1 + Λ₁.sum.1 = l' at hL; rw [← hL]; abel; rfl

end HodgeAtoms
