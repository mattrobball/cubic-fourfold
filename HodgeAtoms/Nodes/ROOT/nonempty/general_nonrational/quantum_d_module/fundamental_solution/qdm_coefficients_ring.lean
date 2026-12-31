module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.rsc_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
public import Mathlib.Data.Finsupp.Order

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- The signed bulk coefficient of a homogeneous element `DirectSum.of v a` is `a` at
degree `v` and zero off it. -/
theorem signedSeriesCoefficient_of_homogeneous
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (v : ℤ)
    (a : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      pieces (v - Finsupp.weight d I.1))
    (w : ℤ) (I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}) :
    signedSeriesCoefficient pieces d ε hEven hParity
        (DirectSum.of (fun u : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          pieces (u - Finsupp.weight d I.1)) v a :
          (signedSeriesRingData pieces d ε hEven hParity).1) w I =
      if w = v then (a I : R) else 0 := by
  classical
  let F := signedCoefficientFamily pieces d ε hEven hParity
  let fam := F.2.2.2.1
  letI : ∀ u, AddCommGroup (fam u) := by
    dsimp only [fam, F, signedCoefficientFamily]
    infer_instance
  have hcast : (DirectSum.of (fun u : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      pieces (u - Finsupp.weight d I.1)) v a :
        (signedSeriesRingData pieces d ε hEven hParity).1) =
      (DirectSum.of fam v a : DirectSum ℤ fam) := rfl
  rw [hcast]
  show ((DirectSum.of fam v a : DirectSum ℤ fam) w I).1 = _
  by_cases hw : w = v
  · rw [hw, DirectSum.of_eq_same (β := fam) v a, ite_eq_left rfl]
  · rw [DirectSum.of_eq_of_ne (β := fam) v w a hw, ite_eq_right hw]
    rfl

/-- The signed bulk coefficient of the `z`-adjoined ring is the signed series coefficient
of the same element indexed by profiles on `WithBot J`. -/
theorem zBulkSeriesCoefficient_eq_signedSeriesCoefficient
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (hPZ : ∀ j : WithBot J, ((Option.elim j 2 d : ℤ) : ZMod 2) =
      Option.elim j 0 ε)
    (x : (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI x =
      signedSeriesCoefficient pieces (fun j : WithBot J => Option.elim j 2 d)
        (fun j : WithBot J => Option.elim j 0 ε) hEven hPZ x w ⟨I, hI⟩ := by
  rfl

/-- The coefficient of a single coordinate of the `z`-adjoined signed bulk series ring. -/
theorem zBulkSeriesCoefficient_coordinate
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (j : WithBot J) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ i : WithBot J, Option.elim i 0 ε = 1 → I i ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesOperations (R := R) pieces d ε hEven hParity).2.1 j) =
      if w = Option.elim j 2 d then
        (if I = Finsupp.single j 1 then (1 : R) else 0) else 0 := by
  classical
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hPZ : ∀ j : WithBot J, ((dz j : ℤ) : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  have hcoord :
      (zBulkSeriesOperations (R := R) pieces d ε hEven hParity).2.1 j =
        DirectSum.of (fun u : ℤ => ∀ K : {K : WithBot J →₀ ℕ //
            ∀ i, εz i = 1 → K i ≤ 1},
          pieces (u - Finsupp.weight dz K.1)) (dz j)
          (fun K => if hK : K.1 = Finsupp.single j 1 then
            ⟨1, by
              rw [hK, Finsupp.weight_single, one_smul, sub_self]
              exact SetLike.one_mem_graded pieces⟩ else 0) := by
    dsimp only [zBulkSeriesOperations]
    rfl
  rw [zBulkSeriesCoefficient_eq_signedSeriesCoefficient pieces d ε hEven hParity w I hI hPZ,
    hcoord]
  have hcc := signedSeriesCoefficient_of_homogeneous pieces dz εz hEven hPZ (dz j)
    (fun K : {K : WithBot J →₀ ℕ // ∀ i, εz i = 1 → K i ≤ 1} =>
      if hK : K.1 = Finsupp.single j 1 then
        ⟨1, by
          rw [hK, Finsupp.weight_single, one_smul, sub_self]
          exact SetLike.one_mem_graded pieces⟩
      else 0)
    w ⟨I, hI⟩
  rw [hcc]
  dsimp only [dz, εz] at *
  by_cases hw : w = Option.elim j 2 d
  · rw [ite_eq_left hw, ite_eq_left hw]
    by_cases hji : I = Finsupp.single j 1
    · rw [dite_eq_left hji, ite_eq_left hji]
    · rw [dite_eq_right hji, ite_eq_right hji]
      rfl
  · rw [ite_eq_right hw, ite_eq_right hw]

/-- For homogeneous factors in the `z`-adjoined signed bulk series ring, the coefficient of
their product is the signed convolution over sub-profiles. -/
theorem zBulkSeriesCoefficient_mul_mem_homogeneous
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (v w t : ℤ)
    (x y : (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.1)
    (hx : x ∈ (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.2.2 v)
    (hy : y ∈ (zBulkSeriesRing (R := R) pieces d ε hEven hParity).1.2.2 w)
    (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity t I hI (x * y) =
      if t = v + w then
        ∑ K ∈ (Finset.Iic I).attach,
          (-1 : 𝕜) ^ (∑ i : WithBot J, ∑ j : WithBot J,
            if j < i then (Option.elim i 0 ε).val * (Option.elim j 0 ε).val *
              K.1 i * (I - K.1) j else 0) •
            (zBulkSeriesCoefficient pieces d ε hEven hParity v K.1
                (fun j hj => (Finset.mem_Iic.mp K.2 j).trans (hI j hj)) x *
              zBulkSeriesCoefficient pieces d ε hEven hParity w (I - K.1)
                (fun j hj => by
                  rw [Finsupp.tsub_apply]
                  exact (Nat.sub_le _ _).trans (hI j hj)) y)
      else 0 := by
  classical
  let dz : WithBot J → ℤ := fun j => Option.elim j 2 d
  let εz : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hPZ : ∀ j : WithBot J, ((dz j : ℤ) : ZMod 2) = εz j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  have hx' : x ∈ (signedSeriesRingData pieces dz εz hEven hPZ).2.2 v := hx
  have hy' : y ∈ (signedSeriesRingData pieces dz εz hEven hPZ).2.2 w := hy
  exact signedSeriesCoefficient_mul_mem_homogeneous pieces dz εz hEven hPZ v w t
    x y hx' hy' ⟨I, hI⟩

end HodgeAtoms
