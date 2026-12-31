module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkSuperPoly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Extension.Generators
public import TauCeti.Algebra.Module.GradedModule.Internal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings



/-- The total-degree grading on the native carrier of the bulk completion. -/
@[no_expose] noncomputable def natConeBulkSuperGrading (R : Type) [CommRing R] (d : PNat → ℕ) :
    TauCeti.InternalGrading R (NatBulkSuperPolynomialAlgebra R d) ℤ :=
  ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
    (superPolyBulkFiltration R d).2.1⟩

/-- The total-degree grading on the cone-bulk algebra after the change of parity indices. -/
noncomputable def coneBulkSuperGrading (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ) :
    TauCeti.InternalGrading R (ConeBulkSuperPoly R d) ℤ :=
  (natConeBulkSuperGrading R d).map (bulkSuperParityAlgEquiv R d).toLinearEquiv

/-- The native degree piece is the sum of its two parity pieces. -/
theorem natConeBulkSuperGrading_piece (R : Type) [CommRing R] (d : PNat → ℕ) (w : ℤ) :
    (natConeBulkSuperGrading R d).piece w =
      ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p) := by
  rfl

/-- The degree piece is the image of the native degree piece under the change of parity indices. -/
theorem coneBulkSuperGrading_piece (R : Type) [CommRing R] (d : PNat → ℕ) (w : ℤ) :
    (coneBulkSuperGrading R d).piece w =
      Submodule.map (bulkSuperParityAlgEquiv R d).toLinearMap
        ((natConeBulkSuperGrading R d).piece w) := by
  exact TauCeti.InternalGrading.map_piece (natConeBulkSuperGrading R d)
    (bulkSuperParityAlgEquiv R d).toLinearEquiv w

/-- The transported bulk-coordinate filtration on the integer-parity algebra. -/
@[no_expose] noncomputable def coneBulkSuperFiltration (R : Type) [CommRing R] (d : PNat → ℕ) (n : ℕ) :
    Ideal (ConeBulkSuperPoly R d) :=
  Ideal.comap (bulkSuperParityAlgEquiv R d).symm.toAlgHom ((superPolyBulkFiltration R d).1 n)

/-- Membership is tested by pulling back along the parity equivalence. -/
theorem mem_coneBulkSuperFiltration (R : Type) [CommRing R] (d : PNat → ℕ) (n : ℕ)
    (x : ConeBulkSuperPoly R d) :
    x ∈ coneBulkSuperFiltration R d n ↔
      (bulkSuperParityAlgEquiv R d).symm x ∈ (superPolyBulkFiltration R d).1 n := by
  rfl

/-- The integer-parity piece is tested by pulling back along the parity equivalence. -/
theorem mem_coneBulkSuperGrading_piece (R : Type) [CommRing R] (d : PNat → ℕ)
    (w : ℤ) (x : ConeBulkSuperPoly R d) :
    x ∈ (coneBulkSuperGrading R d).piece w ↔
      (bulkSuperParityAlgEquiv R d).symm x ∈ (natConeBulkSuperGrading R d).piece w :=
  TauCeti.InternalGrading.mem_map_piece_iff (natConeBulkSuperGrading R d)
    (bulkSuperParityAlgEquiv R d).toLinearEquiv w x

/-- Multiplication adds integer degrees in the cone-bulk algebra. -/
theorem mul_mem_coneBulkSuperGrading_piece (R : Type) [CommRing R] (d : PNat → ℕ)
    (u v : ℤ) {x y : ConeBulkSuperPoly R d}
    (hx : x ∈ (coneBulkSuperGrading R d).piece u)
    (hy : y ∈ (coneBulkSuperGrading R d).piece v) :
    x * y ∈ (coneBulkSuperGrading R d).piece (u + v) := by
  let e := (bulkSuperParityAlgEquiv R d).symm
  have hx' : e x ∈ (natConeBulkSuperGrading R d).piece u :=
    (mem_coneBulkSuperGrading_piece R d u x).1 hx
  have hy' : e y ∈ (natConeBulkSuperGrading R d).piece v :=
    (mem_coneBulkSuperGrading_piece R d v y).1 hy
  rw [natConeBulkSuperGrading_piece R d u] at hx'
  rw [natConeBulkSuperGrading_piece R d v] at hy'
  refine (mem_coneBulkSuperGrading_piece R d (u + v) (x * y)).2 ?_
  change e (x * y) ∈ (natConeBulkSuperGrading R d).piece (u + v)
  rw [map_mul e, natConeBulkSuperGrading_piece R d (u + v)]
  exact (superPolyBulkFiltration R d).2.2.2.1 u v ⟨e x, hx'⟩ ⟨e y, hy'⟩

/-- The transported bulk filtration is descending. -/
theorem coneBulkSuperFiltration_succ_le (R : Type) [CommRing R] (d : PNat → ℕ) (n : ℕ) :
    coneBulkSuperFiltration R d (n + 1) ≤ coneBulkSuperFiltration R d n := by
  intro x hx
  rw [mem_coneBulkSuperFiltration] at hx ⊢
  exact (superPolyBulkFiltration R d).2.2.2.2.1 n hx

/-- The transported bulk ideals are two-sided. -/
theorem coneBulkSuperFiltration_isTwoSided (R : Type) [CommRing R] (d : PNat → ℕ) (n : ℕ) :
    (coneBulkSuperFiltration R d n).IsTwoSided := by
  haveI : ((superPolyBulkFiltration R d).1 n).IsTwoSided :=
    (superPolyBulkFiltration R d).2.2.2.2.2.1 n
  change (Ideal.comap (bulkSuperParityAlgEquiv R d).symm.toAlgHom
    ((superPolyBulkFiltration R d).1 n)).IsTwoSided
  infer_instance

/-- The unit lies in degree zero. -/
theorem one_mem_coneBulkSuperGrading_zero (R : Type) [CommRing R] (d : PNat → ℕ) :
    (1 : ConeBulkSuperPoly R d) ∈ (coneBulkSuperGrading R d).piece 0 := by
  rw [mem_coneBulkSuperGrading_piece, map_one, natConeBulkSuperGrading_piece]
  exact (superPolyBulkFiltration R d).2.2.1

end HodgeAtoms
