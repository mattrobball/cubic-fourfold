module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import all HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- At zero root each coefficient is a rational multiple of the matching loop power. -/
theorem scalarDelSeries_zero_monomial {H : Type*} [CommRing H] [Algebra ℚ H] :
    ∃ c : ℕ → ℚ, c 0 = 1 ∧ ∀ k : ℕ,
      (scalarDelSeries (0 : LaurentPolynomial H)).coeff (k : ℤ) =
        algebraMap ℚ (LaurentPolynomial H) (c k) * LaurentPolynomial.T (k : ℤ) := by
  let R := LaurentPolynomial H
  let A : PowerSeries ℚ := PowerSeries.mk fun k => if k = 0 then 0 else
    ((k : ℚ) * ((k+1 : ℕ) : ℚ))⁻¹ * bernoulli (k+1)
  have hA : PowerSeries.constantCoeff A = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [A]
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero' hA
  let ι := algebraMap ℚ R
  have hb : PowerSeries.HasSubst (PowerSeries.map ι A) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,hA,map_zero])
  have he : scalarDelExponent (0 : R) =
      PowerSeries.rescale (LaurentPolynomial.T 1 : R) (PowerSeries.map ι A) := by
    ext k : 1
    rw [scalarDelExponent_zero_coeff,PowerSeries.coeff_rescale,PowerSeries.coeff_map,
      LaurentPolynomial.T_pow,mul_one]
    unfold A
    rw [PowerSeries.coeff_mk]
    split
    · rw [map_zero,mul_zero]
    · rw [map_mul]
      unfold ι R
      ring
  refine ⟨fun k => PowerSeries.coeff k (PowerSeries.subst A (PowerSeries.exp ℚ)),?_,?_⟩
  · dsimp only
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_subst_exp hA]
  · intro k
    unfold scalarDelSeries scalarDel
    rw [HahnSeries.ofPowerSeries_apply_coeff,he,← PowerSeries.rescale_subst hb,
      ← PowerSeries.map_subst_exp ι ha, PowerSeries.coeff_rescale,PowerSeries.coeff_map,
      LaurentPolynomial.T_pow,mul_one,mul_comm]

/-- The cost of a translation letter is one inverse degree, and the
exponential letter costs two. The rank ignores translation multiplicity. -/
theorem exists_divisorTaylorCone {N J : Type*} [AddCommGroup N]
    (D : AddSubmonoid N) (am : N →+ ℤ) (ham : ∀ d ∈ D, d ≠ 0 → 0 < am d)
    (hDfin : ∀ n : ℤ, {d | d ∈ D ∧ am d ≤ n}.Finite) (s ε : J) :
    ∃ A : AddSubmonoid ((N × ℤ) × (J →₀ ℕ)), ∃ rk : (N × ℤ) × (J →₀ ℕ) →+ ℤ,
      (∀ g, g ∈ A ↔ g.1.1 ∈ D ∧ (g.2 s : ℤ) + 2 * (g.2 ε : ℤ) ≤ g.1.2) ∧
      (∀ g, rk g = am g.1.1 + g.1.2 + (g.2.degree : ℤ) - (g.2 s : ℤ)) ∧
      (∀ g ∈ A, g ≠ 0 → 0 < rk g) ∧ (∀ g ∈ A, g.1.2 ≤ rk g) ∧
      (∀ x ∈ A, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) := by
  let A : AddSubmonoid ((N × ℤ) × (J →₀ ℕ)) :=
    { carrier := {g | g.1.1 ∈ D ∧ (g.2 s : ℤ) + 2 * (g.2 ε : ℤ) ≤ g.1.2}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx,h1⟩ ⟨hy,h2⟩
        refine ⟨D.add_mem hx hy,?_⟩
        simp only [Prod.fst_add,Prod.snd_add,Finsupp.add_apply,Nat.cast_add]
        omega }
  let rk : (N × ℤ) × (J →₀ ℕ) →+ ℤ :=
    { toFun := fun g => am g.1.1 + g.1.2 + (g.2.degree : ℤ) - (g.2 s : ℤ)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Finsupp.add_apply,map_add,Nat.cast_add]
        omega }
  have hn (d : N) (hd : d ∈ D) : 0 ≤ am d := by
    by_cases h : d = 0
    · rw [h,map_zero]
    exact (ham d hd h).le
  have hsub : A ≤ heatCone D s ε := by
    rintro g ⟨h,hg⟩
    exact (mem_heatCone D s ε g).mpr ⟨h,by omega⟩
  refine ⟨A,rk,fun _ => Iff.rfl,fun _ => rfl,?_,?_,?_⟩
  · rintro g ⟨h,hg⟩ h0
    have := hn _ h
    have hd := Finsupp.le_degree s g.2
    change 0 < am g.1.1 + g.1.2 + (g.2.degree : ℤ) - (g.2 s : ℤ)
    by_contra! he
    have h1 : g.1.1 = 0 := by
      by_contra hne
      have := ham _ h hne
      omega
    exact h0 (Prod.ext (Prod.ext h1 (show g.1.2 = 0 by omega))
      ((Finsupp.degree_eq_zero_iff _).mp (by omega)))
  · rintro g ⟨h,hg⟩
    have := hn _ h
    have hd := Finsupp.le_degree s g.2
    change g.1.2 ≤ am g.1.1 + g.1.2 + (g.2.degree : ℤ) - (g.2 s : ℤ)
    omega
  · intro x hx
    apply (heatCone_finite D am ham hDfin s ε x (hsub hx)).subset
    rintro fs ⟨hfs,hx⟩
    exact ⟨fun y hy => ⟨hsub (hfs y hy).1,(hfs y hy).2⟩,hx⟩

/-- Iterating the loop-scaled derivative in a degree-two letter gives a
regular input of weight zero and the rising-factorial coefficient. -/
theorem ordinaryFourierSolutionBulkDerivative_iterate
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (hτodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → τ l m = 0)
    (hvod : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (wtL : L →+ ℤ)
    (hwtL : ∀ d, wtL (exponent d) = 2 *
      numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d)
    (htauW : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (n : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 2)
    (hvW : ∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v l m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 0)
    (a : J) (ha : theta a = 2)
    (hdown : ∀ l m, (l,m+Finsupp.single a 1) ∈ A → (l,m) ∈ A)
    (hbad : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → ∀ z, out l m z = 0) (k : ℕ) :
    ∃ v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      (∀ l m, (l,m) ∉ A → v' l m = 0) ∧
      (∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0) ∧
      (∀ l m (j n : ℕ), ((v' l m).coeff j) n ≠ 0 →
        (n : ℤ) + 2 * (j : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 0) ∧
      OrdinaryFourierSolutionValue Y theta exponent character τ v' (fun l m z =>
        (((m a + 1).ascFactorial k : ℕ) : ℤ) • out l (m + Finsupp.single a k) (z - (k:ℤ))) := by
  induction k generalizing v out with
  | zero => exact ⟨v,hvsupp,hvod,hvW,by simpa using hout⟩
  | succ k ih =>
    obtain ⟨v',hsol,hv',hW',ho'⟩ := ordinaryFourierSolutionBulkDerivative Y theta exponent character
      A τ v out hchar0 hcharAdd hexpAdd hexpZero hexpFibFinite hexpMem hAfinite hτsupp hvsupp
      hτ00 hτodd hvod hparity hout wtL hwtL htauW hvW a
    rw [ha,sub_self] at hW'
    have hb (l : L) (m : J →₀ ℕ) (h : ∃ j, Odd (theta j) ∧ 1 < m j) (z : ℤ) :
        fourierLeftBulkCoefficient theta a m • out l (m + Finsupp.single a 1) (z-1) = 0 := by
      obtain ⟨j,hj,hm⟩ := h
      rw [hbad _ _ ⟨j,hj,by rw [Finsupp.add_apply]; omega⟩,smul_zero]
    obtain ⟨v'',hs,ho,hw,h⟩ := ih v' _ (fun l m hn => hv' l m (mt (hdown l m) hn))
      ho' hsol hW' hb
    refine ⟨v'',hs,ho,hw,?_⟩
    convert h using 1
    funext l m z
    simp only [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_succ,Finsupp.single_add,add_assoc,
      show z - ((k : ℤ)+1) = z-k-1 by omega]
    have he : ¬ Odd (theta a) := by rw [ha]; decide
    by_cases hbad' : ∃ j, Odd (theta j) ∧ 1 < m j
    · obtain ⟨j,hj,hm⟩ := hbad'
      rw [hbad _ _ ⟨j,hj,by rw [Finsupp.add_apply]; omega⟩,smul_zero,smul_zero,smul_zero]
    · have hg (j : J) (hj : Odd (theta j)) : (m + Finsupp.single a k) j ≤ 1 := by
        have hne : a ≠ j := by rintro rfl; contradiction
        rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hne.symm,add_zero]
        exact le_of_not_gt fun h => hbad' ⟨j,hj,h⟩
      rw [fourierLeftBulkCoefficient_of_even _ _ he _ hg,Finsupp.add_apply,Finsupp.single_eq_same,
        ← mul_smul]
      push_cast
      congr 1
      ring
end HodgeAtoms
