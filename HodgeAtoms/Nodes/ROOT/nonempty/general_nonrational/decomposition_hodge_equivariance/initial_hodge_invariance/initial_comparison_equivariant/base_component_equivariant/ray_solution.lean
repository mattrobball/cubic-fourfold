module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.add_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_transform_fiber_mem_qw
import Mathlib.RingTheory.HahnSeries.PowerSeries
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_split

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_exponential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.chamber_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3_mode
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open HodgeAtoms.BlowupCoefficientRings

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Read along the inverse ray, an input whose ordinary solution is the series `raw` is the inverse
primary exponential times `raw`. -/
theorem baseSolution_ray_recover
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let expQ (u : PowerSeries (LaurentPolynomial HX)) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
    let J := Fin N ×ₗ ℕ
    let weight (a : J) := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let ex := (masterFourierNovikovExponents X I r hr codimension g).1
    let C := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1
    ∀ v bx, OrdinaryFourierSolutionValue X weight ex (fun _ => 1) P.source.primary v bx →
      (∀ l m, l ∉ C → v l m = 0) →
      ∀ raw : PowerSeries (LaurentPolynomial HX),
      (∀ k z : ℤ, bx ((-k) • qExponent _) 0 z =
        if 0 ≤ k then (PowerSeries.coeff k.toNat raw).coeff z else 0) →
      ∀ k : ℤ, Polynomial.toLaurent (v ((-k) • qExponent _) 0) =
        if 0 ≤ k then PowerSeries.coeff k.toNat (expQ (-U) * raw) else 0 := by
  intro HX τ U expQ J weight ex C v bx hs hv raw hraw k
  have hneg : ∀ k : ℤ, k < 0 → v ((-k) • qExponent _) 0 = 0 := by
    intro k hk
    refine hv _ 0 ?_
    have hQ0 : ∀ d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        0 ≤ d.2 0 := by
      let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      let : Smooth X.over.hom := X.smooth
      let : IsProjective X.over.hom := X.projective
      exact qwCoordZero_nonneg X.over I r hr codimension g
    unfold C
    rw [(equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1]
    refine sourceCone_not_mem (masterFourierBaseOrder_qw_snd_two X I r hr codimension g) hQ0 ?_ ?_
    · simp [qExponent]
    · simpa [qExponent] using hk
  let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
    Polynomial.toLaurent (v ((-(k : ℤ)) • qExponent _) 0)
  have hact := baseMirrorOriginFixed_action X I n r hr hrn codimension g frame one P hP v bx hs hv
    hneg V (fun k => PowerSeries.coeff_mk _ _)
  have he : raw = expQ U * V := by
    apply PowerSeries.ext
    intro k
    apply LaurentPolynomial.ext
    intro z
    have h := (hraw k z).symm.trans (hact k z)
    simpa only [Int.natCast_nonneg, ite_true, Int.toNat_natCast] using h
  have hu : PowerSeries.constantCoeff U = 0 := by
    obtain ⟨-, ⟨ht0, -⟩, -, -⟩ :=
      baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold U
    rw [PowerSeries.coeff_mk, Nat.cast_zero]
    change LaurentPolynomial.C (τ 0) * LaurentPolynomial.T (-1) = 0
    rw [show τ 0 = 0 from ht0, map_zero, zero_mul]
  have hV : V = expQ (-U) * raw := baseOrigin_exp_inverse U raw V hu he
  split
  next hk =>
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.toNat_natCast, ← hV]
    exact (PowerSeries.coeff_mk m (fun k : ℕ =>
      Polynomial.toLaurent (v ((-(k : ℤ)) • qExponent _) 0))).symm
  next hk => rw [hneg k (by omega), map_zero]

/-- The source exponents over `(0, k)` under the ramified substitution lie on the inverse ray. -/
theorem blowupSubstitution_fibre_ray (A : Type) [AddCommGroup A] (s : ℕ) (hs : (s : ℤ) ≠ 0) :
    let sub := blowupSubstitutionCoordinates A s
    (∀ m : ℤ, (sub.1 ((-m) • qExponent A), sub.2 ((-m) • qExponent A)) = (0, (s : ℤ) * m)) ∧
    ∀ (l : A × (Fin 3 → ℤ)) (k : ℤ), (sub.1 l, sub.2 l) = (0, k) →
      ∃ m : ℤ, k = (s : ℤ) * m ∧ l = (-m) • qExponent A := by
  intro sub
  have h1 (m : ℤ) : (sub.1 ((-m) • qExponent A), sub.2 ((-m) • qExponent A)) =
      (0, (s : ℤ) * m) := by
    unfold sub
    rw [blowupSubstitution_fst_apply, blowupSubstitution_snd_apply]
    refine Prod.ext (Prod.ext (by simp [qExponent]) (funext fun i => ?_)) (by simp [qExponent])
    fin_cases i <;> simp [qExponent]
  refine ⟨h1, fun l k hl => ⟨l.2 2, ?_, ?_⟩⟩
  · exact (congrArg Prod.snd hl).symm.trans (blowupSubstitution_snd_apply s l)
  · refine blowupSubstitution_pair_injective s hs (hl.trans ?_)
    refine Eq.trans ?_ (h1 (l.2 2)).symm
    exact Prod.ext rfl ((congrArg Prod.snd hl).symm.trans (blowupSubstitution_snd_apply s l))

end HodgeAtoms
