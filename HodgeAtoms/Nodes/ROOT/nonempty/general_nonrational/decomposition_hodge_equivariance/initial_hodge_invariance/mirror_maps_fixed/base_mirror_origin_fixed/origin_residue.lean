module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_log
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_reindex

import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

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

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The residue of the logarithm of the base Euler series is the primary ray series. -/
theorem baseMirrorOriginFixed_residue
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
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let E := iritaniBaseEulerSeries X I n r hr hrn codimension
    let logE : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      ∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) •
        PowerSeries.coeff k ((E - 1) ^ (i + 1))
    ∀ k : ℕ, τ k = (PowerSeries.coeff k logE).coeff (-1) := by
  intro HX τ E logE
  let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      Polynomial.toLaurent (P.source.regular ((-(k : ℤ)) • qExponent _) 0)
  let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
  let expQ (u : PowerSeries (LaurentPolynomial HX)) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
  obtain ⟨-, ⟨ht0, hv0⟩, -, -⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  have hfac : E = expQ U * V :=
    (baseMirrorOriginFixed_factorization X I n r hr hrn codimension g frame one hOne P hP).2
  have hu : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold U
    rw [PowerSeries.coeff_mk, Nat.cast_zero]
    change LaurentPolynomial.C (τ 0) * LaurentPolynomial.T (-1) = 0
    rw [show τ 0 = 0 from ht0, map_zero, zero_mul]
  have hv : PowerSeries.constantCoeff V = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold V
    rw [PowerSeries.coeff_mk, Nat.cast_zero, neg_zero, zero_zsmul, hv0, map_one]
  let Z := Subalgebra.center ℂ (LaurentPolynomial HX)
  have hT (m : ℤ) : LaurentPolynomial.T m ∈ Z :=
    Subalgebra.mem_center_iff.mpr fun p => (LaurentPolynomial.commute_T m p).symm.eq
  have hC (x : HX) (hx : ∀ j : ℕ, x j ≠ 0 → Even j) : LaurentPolynomial.C x ∈ Z := by
    apply Subalgebra.mem_center_iff.mpr
    intro p
    apply LaurentPolynomial.ext
    intro m
    rw [LaurentPolynomial.coeff_C_mul, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_mul_single_zero]
    conv_lhs => rhs; rw [← DirectSum.sum_support_of x]
    conv_rhs => lhs; rw [← DirectSum.sum_support_of x]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint X.over)
      (hx j ((DFinsupp.mem_support_toFun x j).mp hj)) (x j) (p.coeff m)).eq
  have hev := equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g
  have hU (i : ℕ) : PowerSeries.coeff i U ∈ Z := by
    unfold U
    rw [PowerSeries.coeff_mk]
    refine Z.mul_mem (hC _ ?_) (hT _)
    intro j hj
    have hd := P.source.primary_degree ((-(i : ℤ)) • qExponent _) 0 j hj
    rw [Finsupp.sum_zero_index] at hd
    obtain ⟨b, hb⟩ := hev ((-(i : ℤ)) • qExponent _)
    rw [Nat.even_iff]
    omega
  have hV (i : ℕ) : PowerSeries.coeff i V ∈ Z := by
    unfold V
    rw [PowerSeries.coeff_mk, congrArg Polynomial.toLaurent (Polynomial.as_sum_range_C_mul_X_pow
      (P.source.regular ((-(i : ℤ)) • qExponent _) 0)), map_sum]
    refine Z.sum_mem fun m _ => ?_
    rw [map_mul, map_pow, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    refine Z.mul_mem (hC _ ?_) (Z.pow_mem (hT 1) m)
    intro j hj
    have hd := P.source.regular_degree ((-(i : ℤ)) • qExponent _) 0 m j hj
    rw [Finsupp.sum_zero_index] at hd
    obtain ⟨b, hb⟩ := hev ((-(i : ℤ)) • qExponent _)
    rw [Nat.even_iff]
    omega
  let l (W : PowerSeries (LaurentPolynomial HX)) := PowerSeries.mk fun k =>
    ∑ i ∈ Finset.range k, ((-1 : ℂ) ^ i / ((i : ℂ) + 1)) • PowerSeries.coeff k ((W - 1) ^ (i + 1))
  have hl : logE = U + l V := by
    change l E = _
    rw [hfac]
    exact baseOrigin_log_mul_exp U V hu hv hU hV
  let W : PowerSeries (Polynomial HX) := PowerSeries.mk fun k =>
    P.source.regular ((-(k : ℤ)) • qExponent _) 0
  have hW : V = PowerSeries.map Polynomial.toLaurent W := by
    apply PowerSeries.ext
    intro k
    unfold V W
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  intro k
  have hreg : (PowerSeries.coeff k (l V)).coeff (-1) = 0 := by
    unfold l
    rw [PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, hW, ← map_one (PowerSeries.map Polynomial.toLaurent),
      ← map_sub, ← map_pow, PowerSeries.coeff_map, LaurentPolynomial.coeff_toLaurent]
    rw [Finsupp.mapDomain_of_notMem_range (f := Nat.castEmbedding) _ (-1)
      (by rintro ⟨m, hm⟩; have hm' : (m : ℤ) = -1 := hm; omega), smul_zero]
  rw [hl, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hreg, add_zero]
  unfold U
  rw [PowerSeries.coeff_mk, LaurentPolynomial.coeff_C_mul_T, ite_eq_left rfl]

end HodgeAtoms
