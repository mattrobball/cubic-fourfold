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

/-- Signed convolution of the scalar coefficients with polynomial sections agrees coefficientwise with the right convolution in the chosen basis, under the support and finiteness hypotheses. -/
@[blueprint "HodgeAtoms.slice_bulk_rightConv_finsum_eq"]
theorem slice_bulk_rightConv_finsum_eq
    {Λ K H Iidx : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    [Ring H] [Algebra ℂ H] [Fintype Iidx]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (deg : K → ℤ) (plain : K → ℕ)
    (hp_iff : ∀ k : K, Odd (deg k) ↔ p k = 1)
    (eI : Iidx ≃ Fin (Fintype.card Iidx))
    (bH : Module.Basis (Fin (Fintype.card Iidx)) ℂ H)
    (φH : Iidx → H) (hφH : ∀ i, bH (eI i) = φH i)
    (degH : Iidx → ℕ)
    (wCoeff : K → (Λ × ℤ) → (K →₀ ℕ) → ℂ)
    (hw_supp : ∀ iK l u, l.1 ∉ Wdeg → wCoeff iK l u = 0)
    (hw_rep : ∀ iK l u, ¬ TauCeti.OddSquarefree p u → wCoeff iK l u = 0)
    (M_col : K → 𝒮(p, eW, A∞))
    (hM_col_w : ∀ iK (d : Wdeg) (u : K →₀ ℕ) (k : ℤ),
      TauCeti.OddSquarefree p u →
        ((((M_col iK).coeff d).coeff u).coeff k).coeff 0 =
          (-1 : ℂ) ^ (TauCeti.oddDegree p u * plain iK) * wCoeff iK (d.val, k) u)
    (vH : K → (Λ × ℤ) → (K →₀ ℕ) → Polynomial H)
    (hvH_supp : ∀ iK l' u', l'.1 ∉ Wdeg → vH iK l' u' = 0)
    (hvH_low : ∀ iK (d' : Wdeg) (u' : K →₀ ℕ), ∃ lo : ℤ, ∀ k' < lo, vH iK (d'.val, k') u' = 0)
    (M_row : Iidx → 𝒮(p, eW, A∞))
    (l : Λ × ℤ) (m : K →₀ ℕ) (n : ℕ)
    (hRightH : ∀ (o : Fin (Fintype.card Iidx)) (d : Wdeg) (k : ℤ),
      ((((M_row (eI.symm o)).coeff d).coeff m).coeff k).coeff (n : ℤ) =
        if TauCeti.OddSquarefree p m then
          (-1 : ℂ) ^ (TauCeti.oddDegree p m * degH (eI.symm o)) *
            ∑ iK : K, ∑ᶠ r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)),
              if r.1.1 + r.2.1 = (d.val, k) ∧ r.1.2 + r.2.2 = m then
                ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                  bH.repr ((((if r.1.1.1 ∈ Wdeg then Polynomial.C (wCoeff iK r.1.1 r.1.2) else 0).map
                    (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
              else 0
        else 0) :
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    (∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), sign s.2 m •
        ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2)).coeff n =
      ∑ i : Iidx, (if hl : l.1 ∈ Wdeg then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * degH i) *
          ((((M_row i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2).coeff n else 0) • φH i := by
  classical
  intro sign
  have hsgn_sq : ∀ (u : K →₀ ℕ) (q : ℕ),
      ((-1 : ℂ) ^ (TauCeti.oddDegree p u * q)) * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * q)) = 1 :=
    fun u q => by rw [← pow_add, ← two_mul, pow_mul (-1 : ℂ) 2, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  have hsq_iff : TauCeti.OddSquarefree p m ↔ ∀ i, Odd (deg i) → m i ≤ 1 := by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp_iff i).mp hi), fun h hi => h ((hp_iff i).mpr hi)⟩
  by_cases hl : l.1 ∈ Wdeg
  · by_cases hsq : TauCeti.OddSquarefree p m
    · have hodd_m : ∀ i, Odd (deg i) → m i ≤ 1 := hsq_iff.mp hsq
      have hSfin_set : {s : (Λ × ℤ) × (K →₀ ℕ) | s.2 ≤ m ∧
          ∃ iK : K, wCoeff iK s.1 s.2 ≠ 0 ∧ vH iK (l - s.1) (m - s.2) ≠ 0}.Finite := by
        let dL : Wdeg := ⟨l.1, hl⟩
        have hW_fin : {d1 : Wdeg | eW d1 < eW dL + 1}.Finite := hfin_eW (eW dL + 1)
        have hM_fin : {u : K →₀ ℕ | u ≤ m}.Finite :=
          Set.Finite.subset (Finset.Iic m).finite_toSet fun u hu => Finset.mem_coe.mpr (Finset.mem_Iic.mpr hu)
        have hk_fin : ∀ (d1 : Wdeg) (u : K →₀ ℕ),
            {k1 : ℤ | ∃ iK : K, wCoeff iK (d1.val, k1) u ≠ 0 ∧
              vH iK (l - (d1.val, k1)) (m - u) ≠ 0}.Finite := by
          intro d1 u
          by_cases hsub : l.1 - d1.val ∈ Wdeg
          · let d2 : Wdeg := ⟨l.1 - d1.val, hsub⟩
            choose loM hloM using fun iK => laurentSeries_coeff_low (((M_col iK).coeff d1).coeff u)
            choose loV hloV using fun iK => hvH_low iK d2 (m - u)
            let lo1 : ℤ := if hne : (Finset.univ : Finset K).Nonempty then Finset.univ.inf' hne loM else 0
            let hi1 : ℤ := if hne : (Finset.univ : Finset K).Nonempty then
              Finset.univ.sup' hne (fun iK => l.2 - loV iK) else l.2
            refine (Finset.Icc lo1 hi1).finite_toSet.subset fun k1 hk1 =>
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
            · obtain ⟨iK, hwne, _⟩ := hk1
              by_contra hlt; push Not at hlt
              have hneK : (Finset.univ : Finset K).Nonempty := ⟨iK, Finset.mem_univ iK⟩
              have hkl : k1 < loM iK := lt_of_lt_of_le hlt
                (by dsimp only [lo1]; rw [dif_pos hneK]; exact Finset.inf'_le loM (Finset.mem_univ iK))
              have hc0 : ((((M_col iK).coeff d1).coeff u).coeff k1).coeff 0 = 0 := by
                rw [hloM iK k1 hkl]; rfl
              by_cases hsqu : TauCeti.OddSquarefree p u
              · rw [hM_col_w iK d1 u k1 hsqu] at hc0
                exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hwne hc0
              · exact hwne (hw_rep iK (d1.val, k1) u hsqu)
            · obtain ⟨iK, _, hvne⟩ := hk1
              by_contra hgt; push Not at hgt
              have hneK : (Finset.univ : Finset K).Nonempty := ⟨iK, Finset.mem_univ iK⟩
              have hhi : l.2 - loV iK ≤ hi1 := by
                dsimp only [hi1]; rw [dif_pos hneK]
                exact Finset.le_sup' (fun iK => l.2 - loV iK) (Finset.mem_univ iK)
              have hlt : l.2 - k1 < loV iK := by omega
              exact hvne (hloV iK (l.2 - k1) hlt)
          · refine Set.finite_empty.subset fun k1 ⟨iK, _, hvne⟩ =>
              hvne (hvH_supp iK (l - (d1.val, k1)) (m - u) hsub)
        refine ((hW_fin.prod hM_fin).biUnion fun p _ =>
          (hk_fin p.1 p.2).image fun k1 => ((p.1.val, k1), p.2)).subset ?_
        rintro ⟨⟨l1, k1⟩, u⟩ ⟨hu, iK, hwne, hvne⟩
        have hl1 : l1 ∈ Wdeg := by by_contra h; exact hwne (hw_supp iK (l1, k1) u h)
        have hl2 : l.1 - l1 ∈ Wdeg := by by_contra h; exact hvne (hvH_supp iK (l - (l1, k1)) (m - u) h)
        have hd_add : (⟨l1, hl1⟩ : Wdeg) + ⟨l.1 - l1, hl2⟩ = dL :=
          Subtype.ext (by change l1 + (l.1 - l1) = l.1; exact add_sub_cancel l1 l.1)
        have he_lt : eW ⟨l1, hl1⟩ < eW dL + 1 := by
          have hnn : 0 ≤ eW ⟨l.1 - l1, hl2⟩ := by
            by_cases h0 : (⟨l.1 - l1, hl2⟩ : Wdeg) = 0
            · rw [h0, map_zero]
            · exact le_of_lt (hpos _ h0)
          have hsum := congrArg eW hd_add
          rw [map_add] at hsum; linarith
        exact Set.mem_iUnion₂.mpr ⟨(⟨l1, hl1⟩, u), ⟨he_lt, hu⟩, k1, ⟨iK, hwne, hvne⟩, rfl⟩
      let Sfin : Finset ((Λ × ℤ) × (K →₀ ℕ)) := hSfin_set.toFinset
      have hsupp_s : (Function.support fun s : (Λ × ℤ) × (K →₀ ℕ) =>
          sign s.2 m • ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) ⊆
          (Sfin : Set ((Λ × ℤ) × (K →₀ ℕ))) := by
        intro s hs
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        rw [Function.mem_support] at hs
        have hsign_ne : sign s.2 m ≠ 0 := fun h => hs (by rw [h, zero_zsmul])
        have hle : s.2 ≤ m := by
          by_contra h; exact hsign_ne (by dsimp only [sign]; exact ite_eq_right fun hc => h hc.1)
        have hsum_ne : ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2) ≠ 0 :=
          fun h => hs (by rw [h, zsmul_zero])
        obtain ⟨iK, -, hiK⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        exact ⟨hle, iK, left_ne_zero_of_smul hiK, right_ne_zero_of_smul hiK⟩
      rw [finsum_eq_sum_of_support_subset _ hsupp_s, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      symm
      have hrhs1 : ∑ i : Iidx, (if hl' : l.1 ∈ Wdeg then
            (-1 : ℂ) ^ (TauCeti.oddDegree p m * degH i) *
              ((((M_row i).coeff ⟨l.1, hl'⟩).coeff m).coeff l.2).coeff n else 0) • φH i =
          ∑ o : Fin (Fintype.card Iidx),
            (∑ iK : K, ∑ᶠ r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)),
              if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
                ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                  bH.repr ((((if r.1.1.1 ∈ Wdeg then Polynomial.C (wCoeff iK r.1.1 r.1.2) else 0).map
                    (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
              else 0) • bH o := by
        rw [← eI.symm.sum_comp]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [dif_pos hl, hRightH o ⟨l.1, hl⟩ l.2, ite_eq_left hsq, ← mul_assoc,
          hsgn_sq m (degH (eI.symm o)), one_mul, ← hφH (eI.symm o), eI.apply_symm_apply]
      rw [hrhs1]
      have hreindex : ∀ (o : Fin (Fintype.card Iidx)) (iK : K),
          (∑ᶠ r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)),
            if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
              ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                bH.repr ((((if r.1.1.1 ∈ Wdeg then Polynomial.C (wCoeff iK r.1.1 r.1.2) else 0).map
                  (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
            else 0) =
          ∑ s ∈ Sfin,
            ((sign s.2 m : ℤ) : ℂ) *
              bH.repr (wCoeff iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o := by
        intro o iK
        let g (s : (Λ × ℤ) × (K →₀ ℕ)) : ℂ :=
          ((sign s.2 m : ℤ) : ℂ) *
            bH.repr (wCoeff iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o
        let f (r : ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ))) : ℂ :=
          if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
            ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
              bH.repr ((((if r.1.1.1 ∈ Wdeg then Polynomial.C (wCoeff iK r.1.1 r.1.2) else 0).map
                (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
          else 0
        have hterm_eq : ∀ s : (Λ × ℤ) × (K →₀ ℕ),
            s.2 ≤ m → f (s, (l - s.1, m - s.2)) = g s := by
          intro s hsle
          dsimp only [f, g, sign]
          rw [ite_eq_left ⟨add_sub_cancel s.1 l, add_tsub_cancel_of_le hsle⟩, ite_eq_left (show s.2 ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 from ⟨hsle, hodd_m⟩)]
          congr 1
          by_cases hs1 : s.1.1 ∈ Wdeg
          · rw [ite_eq_left hs1, Polynomial.map_C, Polynomial.coeff_C_mul, Algebra.smul_def]
          · rw [ite_eq_right hs1, Polynomial.map_zero, zero_mul, Polynomial.coeff_zero,
              hw_supp iK s.1 s.2 hs1, zero_smul]
        let ιPair : ((Λ × ℤ) × (K →₀ ℕ)) → ((Λ × ℤ) × (K →₀ ℕ)) × ((Λ × ℤ) × (K →₀ ℕ)) :=
          fun s => (s, (l - s.1, m - s.2))
        have hι_inj : Function.Injective ιPair := fun s₁ s₂ h => congrArg Prod.fst h
        have hf_supp : Function.support f ⊆ ((Sfin.image ιPair : Finset _) : Set _) := by
          intro r hr
          rw [Function.mem_support] at hr
          have hcond : r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m := by
            by_contra h; exact hr (by dsimp only [f]; exact ite_eq_right h)
          have hsle : r.1.2 ≤ m := hcond.2 ▸ le_self_add
          have hr2_1 : r.2.1 = l - r.1.1 := eq_sub_of_add_eq' hcond.1
          have hr2_2 : r.2.2 = m - r.1.2 := by rw [← hcond.2, add_tsub_cancel_left]
          have hr_eq : r = ιPair r.1 := Prod.ext rfl (Prod.ext hr2_1 hr2_2)
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨r.1, ?_, hr_eq.symm⟩
          rw [Set.Finite.mem_toFinset]
          rw [hr_eq, hterm_eq r.1 hsle] at hr
          have hrepr_ne : bH.repr (wCoeff iK r.1.1 r.1.2 • (vH iK (l - r.1.1) (m - r.1.2)).coeff n) o ≠ 0 :=
            right_ne_zero_of_mul hr
          have hsmul_ne : wCoeff iK r.1.1 r.1.2 • (vH iK (l - r.1.1) (m - r.1.2)).coeff n ≠ 0 :=
            fun h => hrepr_ne (by rw [h, map_zero, Finsupp.zero_apply])
          exact ⟨hsle, iK, left_ne_zero_of_smul hsmul_ne,
            fun h0 => right_ne_zero_of_smul hsmul_ne (by rw [h0, Polynomial.coeff_zero])⟩
        rw [finsum_eq_sum_of_support_subset _ hf_supp, Finset.sum_image (fun s₁ _ s₂ _ h => hι_inj h)]
        refine Finset.sum_congr rfl fun s hs => ?_
        exact hterm_eq s ((Set.Finite.mem_toFinset _).mp hs).1
      simp_rw [hreindex]
      have hswap : ∀ o : Fin (Fintype.card Iidx),
          (∑ iK : K, ∑ s ∈ Sfin,
            ((sign s.2 m : ℤ) : ℂ) *
              bH.repr (wCoeff iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o) =
          bH.repr (∑ s ∈ Sfin,
            (sign s.2 m • ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2)).coeff n) o := by
        intro o
        rw [Finset.sum_comm, map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Polynomial.coeff_smul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul,
          ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        rw [map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun iK _ => ?_
        rw [Polynomial.coeff_smul]
      simp_rw [hswap]
      exact bH.sum_repr _
    · have hnot_odd : ¬ ∀ i, Odd (deg i) → m i ≤ 1 := fun h => hsq (hsq_iff.mpr h)
      have hlhs : (∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), sign s.2 m •
          ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
        have hs0 : sign s.2 m = 0 := by dsimp only [sign]; exact ite_eq_right fun hc => hnot_odd hc.2
        rw [hs0, zero_zsmul]
      rw [hlhs, Polynomial.coeff_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dif_pos hl]
      have hc0 := hRightH (eI i) ⟨l.1, hl⟩ l.2
      rw [eI.symm_apply_apply, ite_eq_right hsq] at hc0
      rw [hc0, mul_zero, zero_smul]
  · have hlhs : (∑ᶠ s : (Λ × ℤ) × (K →₀ ℕ), sign s.2 m •
        ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
      have hsum0 : ∑ iK : K, wCoeff iK s.1 s.2 • vH iK (l - s.1) (m - s.2) = 0 := by
        refine Finset.sum_eq_zero fun iK _ => ?_
        by_cases hs1 : s.1.1 ∈ Wdeg
        · have hs2 : (l - s.1).1 ∉ Wdeg := fun h2 => hl (by
            have heq : s.1.1 + (l - s.1).1 = l.1 := add_sub_cancel s.1.1 l.1
            rw [← heq]; exact Wdeg.add_mem hs1 h2)
          rw [hvH_supp iK (l - s.1) (m - s.2) hs2, smul_zero]
        · rw [hw_supp iK s.1 s.2 hs1, zero_smul]
      rw [hsum0, zsmul_zero]
    rw [hlhs, Polynomial.coeff_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dif_neg hl, zero_smul]

end HodgeAtoms
