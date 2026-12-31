module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.raw_euler_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_exponential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_action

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

/-- The primary column exponentiates to take the regular base column to
the Euler series, and its negative recovers the regular column. -/
theorem baseMirrorOriginFixed_factorization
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
    let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      Polynomial.toLaurent (P.source.regular ((-(k : ℤ)) • qExponent _) 0)
    let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let expQ (u : PowerSeries (LaurentPolynomial HX)) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
    V = expQ (-U) * E ∧ E = expQ U * V := by
  intro HX τ E V U expQ
  obtain ⟨hneg, ⟨ht0, -⟩, -, -⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  obtain ⟨f, bx, bt, cz, -, -, hs, hbx⟩ :=
    baseMirrorOriginFixed_raw_euler X I n r hr hrn codimension g frame one hOne P hP
  have hu : PowerSeries.constantCoeff U = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold U
    rw [PowerSeries.coeff_mk, Nat.cast_zero]
    change LaurentPolynomial.C (τ 0) * LaurentPolynomial.T (-1) = 0
    rw [show τ 0 = 0 from ht0, map_zero, zero_mul]
  suffices he : E = expQ U * V from ⟨baseOrigin_exp_inverse U E V hu he, he⟩
  have hact := baseMirrorOriginFixed_action X I n r hr hrn codimension g frame one P hP
    P.source.regular bx hs (fun l m hl => (P.source.support l m (Or.inl hl)).2)
    (fun k hk => (hneg k hk).2) V (fun k => PowerSeries.coeff_mk _ _)
  apply PowerSeries.ext
  intro k
  apply LaurentPolynomial.ext
  intro z
  have h := (hbx k z).symm.trans (hact k z)
  simpa only [Int.natCast_nonneg, ite_true, Int.toNat_natCast] using h

end HodgeAtoms
