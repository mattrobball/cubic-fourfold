module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient

public section

namespace HodgeAtoms

open scoped Classical

/-- Signed bulk coefficients are additive in the series. -/
theorem zBulkSeriesCoefficient_add
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (x y : (zBulkSeriesRing pieces d ε hEven hParity).1.1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI (x + y) =
      zBulkSeriesCoefficient pieces d ε hEven hParity w I hI x +
        zBulkSeriesCoefficient pieces d ε hEven hParity w I hI y := by
  rfl

/-- Embed a homogeneous element of degree `v` in the signed bulk series ring: its only
coefficient is at the constant monomial in total degree `v`. -/
theorem zBulkSeriesCoefficient_central_of_mem
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (v : ℤ) (r : R) (hr : r ∈ pieces v) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r) =
      if w = v then (if I = 0 then r else 0) else 0 := by
  classical
  let δ : WithBot J → ℤ := fun j => Option.elim j 2 d
  let p : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hp : ∀ j, (δ j : ZMod 2) = p j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let Index := {K : WithBot J →₀ ℕ // ∀ j, p j = 1 → K j ≤ 1}
  let fam : ℤ → Type _ := fun u => ∀ K : Index, pieces (u - Finsupp.weight δ K.1)
  let data := gradedCompletionIdentification_coefficientRing pieces δ p hEven hp
  let : DirectSum.GRing fam := data.choose
  let ι := data.choose_spec.2.1.choose
  let z : Index := ⟨0, by intro j _; simp⟩
  have hr' : r ∈ pieces (v - Finsupp.weight δ z.1) := by
    simpa [z] using hr
  let value : fam v := Pi.single z ⟨r, hr'⟩
  have hι : ι r = DirectSum.of fam v value :=
    data.choose_spec.2.1.choose_spec.1 v ⟨r, hr⟩
  show (((ι r : DirectSum ℤ fam) w ⟨I, hI⟩).1) = _
  rw [hι]
  by_cases hw : w = v
  · subst w
    rw [DirectSum.of_eq_same (β := fam) v value, ite_eq_left rfl]
    by_cases hi : I = 0
    · subst I
      rw [ite_eq_left rfl]
      change (value z).1 = r
      simp [value]
    · have hne : (⟨I, hI⟩ : Index) ≠ z := fun h => hi (congrArg Subtype.val h)
      rw [ite_eq_right hi]
      dsimp only [value]
      rw [Pi.single_eq_of_ne hne]
      rfl
  · rw [DirectSum.of_eq_of_ne (β := fam) v w value hw, ite_eq_right hw]
    rfl

/-- The signed bulk coefficients of an embedded coefficient element are its homogeneous
components at the constant monomial. -/
theorem zBulkSeriesCoefficient_central
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (r : R) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r) =
      if I = 0 then (DirectSum.decompose pieces r w : R) else 0 := by
  classical
  induction r using DirectSum.Decomposition.inductionOn pieces with
  | zero =>
    have h := zBulkSeriesCoefficient_central_of_mem pieces d ε hEven hParity w 0
      (zero_mem _) w I hI
    rw [h]
    simp
  | @homogeneous i m =>
    rw [zBulkSeriesCoefficient_central_of_mem pieces d ε hEven hParity i m.1 m.2 w I hI]
    by_cases hw : w = i
    · subst w
      rw [ite_eq_left rfl, DirectSum.decompose_of_mem_same pieces m.2]
    · rw [ite_eq_right hw, DirectSum.decompose_of_mem_ne pieces m.2 (Ne.symm hw)]
      simp
  | add a b ha hb =>
    rw [map_add, zBulkSeriesCoefficient_add, ha, hb, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add]
    split_ifs <;> simp

end HodgeAtoms
