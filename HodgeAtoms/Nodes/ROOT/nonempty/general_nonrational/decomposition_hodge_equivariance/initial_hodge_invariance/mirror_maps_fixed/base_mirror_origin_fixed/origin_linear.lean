module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.raw_euler_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_reindex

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

/-- At first order the Euler product has just its residue term. The
regular factor cannot contribute to that negative Laurent coefficient. -/
theorem baseMirrorOriginFixed_linear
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
    let _HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let E := iritaniBaseEulerSeries X I n r hr hrn codimension
    PowerSeries.coeff 1 E = LaurentPolynomial.C (τ 1) * LaurentPolynomial.T (-1) := by
  intro HX τ E
  let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      Polynomial.toLaurent (P.source.regular ((-(k : ℤ)) • qExponent _) 0)
  let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
  let expQ (u : PowerSeries (LaurentPolynomial HX)) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
  obtain ⟨-, ⟨-, hv0⟩, -, hv⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  have hfac : E = expQ U * V :=
    (baseMirrorOriginFixed_factorization X I n r hr hrn codimension g frame one hOne P hP).2
  have hzero : PowerSeries.coeff 0 V = 1 := by
    unfold V
    rw [PowerSeries.coeff_mk, Nat.cast_zero, neg_zero, zero_zsmul, hv0, map_one]
  have hex0 : PowerSeries.coeff 0 (expQ U) = 1 := by
    simp [expQ]
  have hex1 : PowerSeries.coeff 1 (expQ U) = LaurentPolynomial.C (τ 1) * LaurentPolynomial.T (-1) := by
    simp [expQ, Finset.sum_range_succ, PowerSeries.coeff_one, U]
  have hv1 : (PowerSeries.coeff 1 V).coeff (-1) = 0 := hv 1 (-1) (by omega)
  have hres : (PowerSeries.coeff 1 E).coeff (-1) = τ 1 := by
    rw [hfac, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (expQ U) * PowerSeries.coeff b V)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hex0, hex1, hzero, one_mul, mul_one,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul_T,
      hv1, ite_true]
  apply LaurentPolynomial.ext
  intro z
  rw [LaurentPolynomial.coeff_C_mul_T]
  split
  next hz => subst z; exact hres
  next hz =>
    unfold E
    rw [baseEuler_positive_coeff X I n r hr hrn codimension g 1 (by omega) z]
    split
    · have hn : (z + (1 : ℕ) : ℤ).toNat ≠ 0 := by omega
      simp only [Nat.sub_self, List.range_zero, List.map_nil, List.prod_nil,
        Polynomial.coeff_one, ite_eq_right hn, map_zero, smul_zero]
    · rfl

end HodgeAtoms
