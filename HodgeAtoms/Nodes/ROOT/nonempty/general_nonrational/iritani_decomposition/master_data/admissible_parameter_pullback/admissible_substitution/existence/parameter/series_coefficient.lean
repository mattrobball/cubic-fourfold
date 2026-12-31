module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient

public section

namespace HodgeAtoms

/-- A homogeneous element of the coefficient algebra, seen as a signed bulk series, has only
the constant monomial in its own degree. -/
@[blueprint "HodgeAtoms.zBulkSeriesCoefficient_of_homogeneous"]
theorem zBulkSeriesCoefficient_of_homogeneous
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (w₀ : ℤ) (r : R) (hr : r ∈ pieces w₀) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r) =
      if w = w₀ then (if I = 0 then r else 0) else 0 := by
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
  have hr' : r ∈ pieces (w₀ - Finsupp.weight δ z.1) := by
    simpa [z] using hr
  let value : fam w₀ := Pi.single z ⟨r, hr'⟩
  have hι : ι r = DirectSum.of fam w₀ value :=
    data.choose_spec.2.1.choose_spec.1 w₀ ⟨r, hr⟩
  show (((ι r : DirectSum ℤ fam) w ⟨I, hI⟩).1) = _
  rw [hι]
  by_cases hw : w = w₀
  · subst w
    rw [DirectSum.of_eq_same (β := fam) w₀ value, ite_eq_left rfl]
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
  · rw [DirectSum.of_eq_of_ne (β := fam) w₀ w value hw, ite_eq_right hw]
    rfl

/-- A function of the coefficient of a homogeneous element, seen as a signed bulk series,
vanishes away from its own degree and the trivial exponent, when it vanishes at zero. -/
@[blueprint "HodgeAtoms.apply_zBulkSeriesCoefficient_of_homogeneous"]
theorem apply_zBulkSeriesCoefficient_of_homogeneous
    {𝕜 R C : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] [Zero C]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (f : R → C) (w₀ : ℤ) (r : R) (hr : r ∈ pieces w₀) (hf : f 0 = 0)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) (c : C)
    (hc : w = w₀ → I = 0 → f r = c) (hc' : ¬ (w = w₀ ∧ I = 0) → c = 0) :
    f (zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r)) = c := by
  classical
  rw [zBulkSeriesCoefficient_of_homogeneous pieces d ε hEven hParity w₀ r hr w I hI]
  by_cases hw : w = w₀
  · by_cases hi : I = 0
    · rw [if_pos hw, if_pos hi]
      exact hc hw hi
    · rw [if_pos hw, if_neg hi, hf]
      exact (hc' fun h => hi h.2).symm
  · rw [if_neg hw, hf]
    exact (hc' fun h => hw h.1).symm

/-- Apply a coefficient function on an ambient ring to the coefficient of a homogeneous element
of a subalgebra, viewed as a signed bulk series. The subalgebra and ambient ring are variables, so
instantiating the lemma does not unfold the geometric coefficient ring. -/
@[blueprint "HodgeAtoms.apply_zBulkSeriesCoefficient_subalgebra_coeff"]
theorem apply_zBulkSeriesCoefficient_subalgebra_coeff
    {𝕜 T M C : Type*}
    [CommRing 𝕜] [CommRing T] [Algebra 𝕜 T] [AddCommMonoid M] [Zero C]
    (R : Subalgebra 𝕜 T) (coeff : T → M → C)
    (pieces : ℤ → Submodule 𝕜 ↥R) (grading : GradedAlgebra pieces)
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (m : M) (w₀ : ℤ) (r : ↥R) (hr : r ∈ pieces w₀)
    (h0 : coeff (0 : T) m = 0)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1) (c : C)
    (hc : w = w₀ → I = 0 → coeff (r : T) m = c)
    (hc' : ¬ (w = w₀ ∧ I = 0) → c = 0) :
    letI : GradedAlgebra pieces := grading
    (fun x : ↥R => coeff (x : T) m)
      (zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r)) = c := by
  letI : GradedAlgebra pieces := grading
  have hf0 : (fun y : ↥R => coeff (y : T) m) 0 = 0 := by
    simpa using h0
  exact apply_zBulkSeriesCoefficient_of_homogeneous pieces d ε hEven hParity
    (fun y => coeff (y : T) m) w₀ r hr hf0 w I hI c hc hc'

end HodgeAtoms
