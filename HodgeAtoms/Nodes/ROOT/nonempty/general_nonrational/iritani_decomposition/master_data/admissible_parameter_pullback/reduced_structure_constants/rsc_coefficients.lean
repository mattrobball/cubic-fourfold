module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Antidiagonal

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- The coefficient of a product of two homogeneous elements of a signed series ring
at degree `v + w` and admissible profile `K` is the signed convolution sum over
sub-profiles `I ≤ K`: the Koszul sign from crossing pairs, acting on the product of
the coefficient of the first factor at `I` and of the second at `K - I`. -/
theorem signedSeriesCoefficient_mul_of_homogeneous {𝕜 R : Type*} [CommRing 𝕜] [CommRing R]
    [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (v w : ℤ)
    (a : ∀ K : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1}, pieces (v - Finsupp.weight d K.1))
    (b : ∀ K : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1}, pieces (w - Finsupp.weight d K.1))
    (x y : (signedSeriesRingData pieces d ε hEven hParity).1)
    (hx : x = (DirectSum.of (fun u : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          pieces (u - Finsupp.weight d I.1)) v a :
        (signedSeriesRingData pieces d ε hEven hParity).1))
    (hy : y = (DirectSum.of (fun u : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          pieces (u - Finsupp.weight d I.1)) w b :
        (signedSeriesRingData pieces d ε hEven hParity).1))
    (K : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1}) :
    signedSeriesCoefficient pieces d ε hEven hParity (x * y) (v + w) K =
      ∑ I ∈ (Finset.Iic K.1).attach,
        (-1 : 𝕜) ^ (∑ i : J, ∑ j : J,
          if j < i then (ε i).val * (ε j).val * I.1 i * (K.1 - I.1) j else 0) •
          ((a ⟨I.1, fun j hj => (Finset.mem_Iic.mp I.2 j).trans (K.2 j hj)⟩ : R) *
            (b ⟨K.1 - I.1, fun j hj => by
              rw [Finsupp.tsub_apply]
              exact (Nat.sub_le _ _).trans (K.2 j hj)⟩ : R)) := by
  subst hx
  subst hy
  classical
  let fam : ℤ → Type _ :=
    fun u => ∀ K : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1},
      pieces (u - Finsupp.weight d K.1)
  let completions :=
    @gradedCompletionIdentification_coefficientRing 𝕜 R _ _ _ pieces _ J _ _ d ε hEven hParity
  letI : DirectSum.GRing fam := completions.choose
  have hmul := completions.choose_spec.1
  show (((DirectSum.of fam v a * DirectSum.of fam w b : DirectSum ℤ fam) (v + w) K).1) = _
  rw [DirectSum.of_mul_of, DirectSum.of_eq_same (β := fam) (v + w), hmul v w a b]
  dsimp only [signedCoefficientFamily]
  simp only [Submodule.coe_sum]

/-- For carrier elements in the homogeneous subgroups of degrees `v` and `w`, the
signed series coefficient of their product at any degree `t` and admissible profile
`K` is zero off `v + w`, and at `v + w` it is the signed convolution of their
homogeneous coefficients. -/
theorem signedSeriesCoefficient_mul_mem_homogeneous {𝕜 R : Type*} [CommRing 𝕜] [CommRing R]
    [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (v w t : ℤ)
    (x y : (signedSeriesRingData pieces d ε hEven hParity).1)
    (hx : x ∈ (signedSeriesRingData pieces d ε hEven hParity).2.2 v)
    (hy : y ∈ (signedSeriesRingData pieces d ε hEven hParity).2.2 w)
    (K : {K : J →₀ ℕ // ∀ j, ε j = 1 → K j ≤ 1}) :
    signedSeriesCoefficient pieces d ε hEven hParity (x * y) t K =
      if t = v + w then
        ∑ I ∈ (Finset.Iic K.1).attach,
          (-1 : 𝕜) ^ (∑ i : J, ∑ j : J,
            if j < i then (ε i).val * (ε j).val * I.1 i * (K.1 - I.1) j else 0) •
            (signedSeriesCoefficient pieces d ε hEven hParity x v
                ⟨I.1, fun j hj => (Finset.mem_Iic.mp I.2 j).trans (K.2 j hj)⟩ *
              signedSeriesCoefficient pieces d ε hEven hParity y w
                ⟨K.1 - I.1, fun j hj => by
                  rw [Finsupp.tsub_apply]
                  exact (Nat.sub_le _ _).trans (K.2 j hj)⟩)
      else 0 := by
  classical
  let F := signedCoefficientFamily pieces d ε hEven hParity
  let fam := F.2.2.2.1
  letI : ∀ u, AddCommGroup (fam u) := by
    dsimp only [fam, F, signedCoefficientFamily]
    infer_instance
  let completions :=
    @gradedCompletionIdentification_coefficientRing 𝕜 R _ _ _ pieces _ J _ _ d ε hEven hParity
  letI : DirectSum.GRing fam := completions.choose
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hx' : x = (DirectSum.of fam v a :
      (signedSeriesRingData pieces d ε hEven hParity).1) := ha.symm
  have hy' : y = (DirectSum.of fam w b :
      (signedSeriesRingData pieces d ε hEven hParity).1) := hb.symm
  have hxa : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      signedSeriesCoefficient pieces d ε hEven hParity x v I = (a I : R) := by
    intro I
    rw [hx']
    show ((DirectSum.of fam v a : DirectSum ℤ fam) v I).1 = (a I : R)
    rw [DirectSum.of_eq_same (β := fam) v a]
  have hyb : ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      signedSeriesCoefficient pieces d ε hEven hParity y w I = (b I : R) := by
    intro I
    rw [hy']
    show ((DirectSum.of fam w b : DirectSum ℤ fam) w I).1 = (b I : R)
    rw [DirectSum.of_eq_same (β := fam) w b]
  by_cases ht : t = v + w
  · subst ht
    rw [if_pos rfl]
    have hmul :=
      signedSeriesCoefficient_mul_of_homogeneous (𝕜 := 𝕜) (R := R) pieces d ε hEven hParity
        v w a b x y hx' hy' K
    rw [hmul]
    apply Finset.sum_congr rfl
    intro I _
    rw [hxa, hyb]
  · rw [if_neg ht, hx', hy']
    show (((DirectSum.of fam v a * DirectSum.of fam w b : DirectSum ℤ fam) t K).1) = 0
    have hprod :
        (DirectSum.of fam v a * DirectSum.of fam w b : DirectSum ℤ fam) =
          DirectSum.of fam (v + w) (GradedMonoid.GMul.mul a b) :=
      DirectSum.of_mul_of a b
    refine (congrArg (fun z : DirectSum ℤ fam => (z t K).1) hprod).trans ?_
    exact congrArg (fun a : fam t => (a K).1)
      (DirectSum.of_eq_of_ne (β := fam) (v + w) t _ ht)

end HodgeAtoms
