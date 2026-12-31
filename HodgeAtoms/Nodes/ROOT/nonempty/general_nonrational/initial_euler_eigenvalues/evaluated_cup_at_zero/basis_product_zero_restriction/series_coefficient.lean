module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient

public section

namespace HodgeAtoms

/-- A homogeneous element of the coefficient algebra, viewed as a series, has every signed bulk
coefficient equal to zero or to the element itself. -/
theorem zBulkSeriesCoefficient_of_mem
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (r : R) (v : ℤ) (hr : r ∈ pieces v) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r) = 0 ∨
      zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r) = r := by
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
  show (((ι r : DirectSum ℤ fam) w ⟨I, hI⟩).1) = 0 ∨ (((ι r : DirectSum ℤ fam) w ⟨I, hI⟩).1) = r
  rw [hι]
  by_cases hw : w = v
  · subst w
    rw [DirectSum.of_eq_same (β := fam) v value]
    by_cases hi : (⟨I, hI⟩ : Index) = z
    · right
      rw [hi]
      simp [value]
    · left
      dsimp only [value]
      rw [Pi.single_eq_of_ne hi]
      rfl
  · left
    rw [DirectSum.of_eq_of_ne (β := fam) v w value hw]
    rfl

end HodgeAtoms
