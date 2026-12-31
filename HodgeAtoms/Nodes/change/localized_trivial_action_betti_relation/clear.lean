module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Group.Units.Hom

public section

open scoped BigOperators

namespace HodgeAtoms.Stack

/-- If every relation among `x i` with coefficients coming from `R` maps to a relation among
`y i`, then the same holds for arbitrary coefficients in the localization. -/
theorem localizedLinearCombination_zero_of_integral
    {R I A M N : Type*} [CommRing R] (S : Submonoid R) [CommRing A]
    [AddCommGroup M] [Module (Localization S) M] [AddCommGroup N] [Module A N]
    (φ : Localization S →+* A) (x : I → M) (y : I → N)
    (h : ∀ (s : Finset I) (c : I → R),
      (∑ i ∈ s, algebraMap R (Localization S) (c i) • x i) = 0 →
      (∑ i ∈ s, φ (algebraMap R (Localization S) (c i)) • y i) = 0) :
    ∀ (s : Finset I) (b : I → Localization S),
      (∑ i ∈ s, b i • x i) = 0 →
      (∑ i ∈ s, φ (b i) • y i) = 0 := by
  classical
  intro s b hb
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples S s b
  have hc_exists : ∀ i : I, i ∈ s → ∃ c : R,
      algebraMap R (Localization S) c = (d : R) • b i := by
    intro i hi
    have hmem : (d : R) • b i ∈ (algebraMap R (Localization S)).rangeS := hd i hi
    exact (RingHom.mem_rangeS (f := algebraMap R (Localization S))).mp hmem
  let c : I → R := fun i => if hi : i ∈ s then Classical.choose (hc_exists i hi) else 0
  have hc : ∀ i ∈ s, algebraMap R (Localization S) (c i) = (d : R) • b i := by
    intro i hi
    dsimp [c]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hc_exists i hi)
  have hb_integral : ∑ i ∈ s, algebraMap R (Localization S) (c i) • x i = 0 := by
    calc
      ∑ i ∈ s, algebraMap R (Localization S) (c i) • x i
          = ∑ i ∈ s, algebraMap R (Localization S) (d : R) • (b i • x i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [hc i hi, Algebra.smul_def, mul_smul]
      _ = algebraMap R (Localization S) (d : R) • ∑ i ∈ s, b i • x i := by
              exact (Finset.smul_sum).symm
      _ = 0 := by rw [hb, smul_zero]
  have hy0 : ∑ i ∈ s, φ (algebraMap R (Localization S) (c i)) • y i = 0 :=
    h s c hb_integral
  have hfactor :
      ∑ i ∈ s, φ (algebraMap R (Localization S) (c i)) • y i =
        φ (algebraMap R (Localization S) (d : R)) • ∑ i ∈ s, φ (b i) • y i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hc i hi, Algebra.smul_def, map_mul, mul_smul]
  have hy_factor : φ (algebraMap R (Localization S) (d : R)) •
      ∑ i ∈ s, φ (b i) • y i = 0 := by
    rw [← hfactor]
    exact hy0
  have hunit : IsUnit (φ (algebraMap R (Localization S) (d : R))) :=
    IsUnit.map φ (IsLocalization.map_units (M := S) (Localization S) d)
  exact (hunit.smul_eq_zero).mp hy_factor

end HodgeAtoms.Stack
