module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.explicit
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.reindex
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_cone
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.unique

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- For Novikov exponents with a Laurent variable whose poles are bounded: the divisor derivative of a
family over the cone with bounded poles is again such a family, and its solution value is the divisor
derivative of the value of `v`. -/
theorem divisorVPrime_of_pole_cone
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (cone : AddSubmonoid Λ) (ρ : Λ × (J →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpFib : ∀ x : Λ × ℤ, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d).1 ∈ cone)
    (bound : Λ → (J →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (hexpLow : ∀ d, -(bound (exponent d).1 0 : ℤ) ≤ (exponent d).2)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l.1 ∉ cone → τ l m = 0)
    (hτlow : ∀ l m k, k < -(bound l m : ℤ) → τ (l, k) m = 0)
    (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (hparity : ∀ (l : Λ × ℤ) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : Λ × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, l.1 ∉ cone → v l m = 0)
    (hvlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (η : Λ × ℤ →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n) :
    (∀ l m, l.1 ∉ cone → divisorVPrime Y theta exponent character b deg B cor η D τ v l m = 0) ∧
    (∀ l m, ∃ low : ℤ, ∀ k < low,
      divisorVPrime Y theta exponent character b deg B cor η D τ v (l, k) m = 0) ∧
    OrdinaryFourierSolutionValue Y theta exponent character τ
      (divisorVPrime Y theta exponent character b deg B cor η D τ v)
      (fun l m z => η l • out l m (z - 1) + D * out l m z) := by
  choose low hlow using hvlow
  obtain ⟨A, c₀, hAfin, hAcone, hAlow, hAbound, hAv⟩ := exists_poleConeSubmonoid cone ρ hρpos hρfin
    bound hbound0 low
  -- the translate
  let s : Λ × ℤ := (0, (c₀ : ℤ))
  have hs : ∀ (l : Λ) (k : ℤ), ((l, k) : Λ × ℤ) - s = (l, k - c₀) := fun l k =>
    Prod.ext (sub_zero l) rfl
  have hs' : ∀ (l : Λ) (k : ℤ), ((l, k) : Λ × ℤ) + s = (l, k + c₀) := fun l k =>
    Prod.ext (add_zero l) rfl
  let V : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    fun l => v (l - s)
  have hVA : ∀ l m, (l, m) ∉ A → V l m = 0 := by
    rintro ⟨l, k⟩ m h
    show v ((l, k) - s) m = 0
    rw [hs]
    by_cases hl : l ∈ cone
    · exact hlow l m _ (not_le.mp fun hk => h (hAv l hl k m hk))
    · exact hv _ m hl
  have hτA : ∀ l m, (l, m) ∉ A → τ l m = 0 := by
    rintro ⟨l, k⟩ m h
    by_cases hl : l ∈ cone
    · exact hτlow l m k (not_le.mp fun hk => h (hAbound l hl k m hk))
    · exact hτsupp _ m hl
  have hAm : ∀ d, (exponent d, (0 : J →₀ ℕ)) ∈ A := fun d => hAbound _ (hexpMem d) _ 0 (hexpLow d)
  have hshift := ordinaryFourierSolutionValue_shift Y theta exponent character τ s hout
  have hval := ordinaryFourierSolutionValue_divisor Y theta exponent character A τ V
    (fun l => out (l - s)) hcharAdd hexpAdd hexpFib hAm hAfin hτA hVA (hτ0 0 le_rfl) hparity hshift
    b deg hb B cor hIn η D hDiv
  have hsupp : ∀ l m, (l, m) ∉ A →
      divisorVPrime Y theta exponent character b deg B cor η D τ V l m = 0 :=
    divisorVPrime_support Y theta exponent character A hAfin hexpFib hAm τ V hτA hVA (hτ0 0 le_rfl) b deg
      B cor hIn η D
  -- the divisor derivative of the translate
  have hT : FourierCoefficientReindex (AddMonoidHom.id (Λ × ℤ)) τ τ := by
    have h := fourierCoefficientReindex_translate τ (0 : Λ × ℤ)
    simp only [add_zero, sub_zero] at h
    exact h
  have hV : FourierCoefficientReindex (fun l => AddMonoidHom.id (Λ × ℤ) l + s)
      (fun l m => (1 : ℂ) • v l m) V := by
    simp only [one_smul]
    exact fourierCoefficientReindex_translate v s
  have hV' : FourierCoefficientReindex (fun l => AddMonoidHom.id (Λ × ℤ) l + s)
      (fun l m => (1 : ℂ) • divisorVPrime Y theta exponent character b deg B cor η D τ v l m)
      (fun l => divisorVPrime Y theta exponent character b deg B cor η D τ v (l - s)) := by
    simp only [one_smul]
    exact fourierCoefficientReindex_translate _ s
  have htr : ∀ l m, divisorVPrime Y theta exponent character b deg B cor η D τ v (l - s) m +
      η s • (Polynomial.X * V l m) =
        divisorVPrime Y theta exponent character b deg B cor η D τ V l m :=
    divisorVPrime_reindex Y theta exponent character b deg B cor hIn τ v hodd η D
      (AddMonoidHom.id (Λ × ℤ)) (fun _ _ h => h) s 1 η (fun _ => rfl) τ V hT hV _ hV'
  have hzero : ∀ l m, (l + s, m) ∉ A →
      divisorVPrime Y theta exponent character b deg B cor η D τ v l m = 0 := by
    intro l m h
    have h1 := htr (l + s) m
    rwa [hsupp _ _ h, hVA _ _ h, mul_zero, smul_zero, add_zero, add_sub_cancel_right] at h1
  refine ⟨?_, fun l m => ?_, ?_⟩
  · rintro ⟨l, k⟩ m hl
    refine hzero _ m fun h => hl ?_
    rw [hs'] at h
    exact hAcone _ _ _ h
  · obtain ⟨lo, hlo⟩ := hAlow l m
    refine ⟨lo - c₀, fun k hk => hzero _ m ?_⟩
    rw [hs']
    exact hlo _ (by omega)
  · have h := ordinaryFourierSolutionValue_shift Y theta exponent character τ (-s)
      (ordinaryFourierSolutionValue_add Y theta exponent character τ hval
        (ordinaryFourierSolutionValue_smul Y theta exponent character τ (-(η s))
          (ordinaryFourierSolutionValue_X_mul Y theta exponent character τ hshift)))
    have hl : ∀ l : Λ × ℤ, l - -s - s = l := fun l => by rw [sub_neg_eq_add, add_sub_cancel_right]
    refine Eq.mpr (congrArg₂ (OrdinaryFourierSolutionValue Y theta exponent character τ)
      (funext fun l => funext fun m => ?_) (funext fun l => funext fun m => funext fun z => ?_)) h
    · show _ = divisorVPrime Y theta exponent character b deg B cor η D τ V (l - -s) m +
        -(η s) • (Polynomial.X * V (l - -s) m)
      rw [← htr, hl, neg_smul, add_neg_cancel_right]
    · show _ = η (l - -s) • out (l - -s - s) m (z - 1) + D * out (l - -s - s) m z +
        -(η s) • out (l - -s - s) m (z - 1)
      rw [hl, sub_neg_eq_add, map_add, add_smul, neg_smul]
      abel

/-- For Novikov exponents with a Laurent variable whose poles are bounded: a family with bounded poles
whose solution value is the divisor derivative of the value of `v`, corrected by a constant multiple of
the loop shift and by a multiple of a translate in the Laurent variable, is `z η v + (η τ + D) ⋆_τ v`
with the same two corrections. -/
theorem eq_divisorVPrime_of_pole_cone
    (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (cone : AddSubmonoid Λ) (ρ : Λ × (J →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, d ≠ 0 → (exponent d).1 ≠ 0)
    (hexpFib : ∀ x : Λ × ℤ, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d).1 ∈ cone)
    (bound : Λ → (J →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (hexpLow : ∀ d, -(bound (exponent d).1 0 : ℤ) ≤ (exponent d).2)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l.1 ∉ cone → τ l m = 0)
    (hτlow : ∀ l m k, k < -(bound l m : ℤ) → τ (l, k) m = 0)
    (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    (hparity : ∀ (l : Λ × ℤ) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v v' : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : Λ × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hv : ∀ l m, l.1 ∉ cone → v l m = 0) (hv' : ∀ l m, l.1 ∉ cone → v' l m = 0)
    (hvlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (hvlow' : ∀ l m, ∃ low : ℤ, ∀ k < low, v' (l, k) m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hodd' : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hout : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (η : Λ × ℤ →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (n : ℕ),
      ∑ i, b.repr D i • (((fourierLeftBulkCoefficient
          (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (n + 1)) =
        η (exponent d) • genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P (n + 1) +
        D * genusZeroFundamentalSolution B b (fun j => decide (deg j % 2 = 1)) cor (b t)
          (decide (deg t % 2 = 1)) d P n)
    (c κ : ℂ) (u : ℤ)
    (hout' : OrdinaryFourierSolutionValue Y theta exponent character τ v'
      (fun l m z => (η l + c) • out l m (z - 1) + D * out l m z - κ • out (l.1, l.2 + u) m z))
    (l : Λ × ℤ) (m : J →₀ ℕ) :
    v' l m = divisorVPrime Y theta exponent character b deg B cor η D τ v l m +
      c • (Polynomial.X * v l m) - κ • v (l.1, l.2 + u) m := by
  obtain ⟨hsupp, hlow, hval⟩ := divisorVPrime_of_pole_cone Y theta exponent character hcharAdd cone ρ
    hρpos hρfin hexpAdd hexpFib hexpMem bound hbound0 hexpLow τ hτsupp hτlow hτ0 hparity v out hv hvlow
    hodd hout b deg hb B cor hIn η D hDiv
  have hexp0 : exponent 0 = 0 := by
    have h := hexpAdd 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  let R : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := fun l m =>
    divisorVPrime Y theta exponent character b deg B cor η D τ v l m +
      c • (Polynomial.X * v l m) - κ • v (l.1, l.2 + u) m
  have hR0 : ∀ l m, divisorVPrime Y theta exponent character b deg B cor η D τ v l m = 0 → v l m = 0 →
      v (l.1, l.2 + u) m = 0 → R l m = 0 := by
    intro l m h1 h2 h3
    show divisorVPrime Y theta exponent character b deg B cor η D τ v l m +
      c • (Polynomial.X * v l m) - κ • v (l.1, l.2 + u) m = 0
    rw [h1, h2, h3, mul_zero, smul_zero, smul_zero, add_zero, sub_zero]
  have hRval : OrdinaryFourierSolutionValue Y theta exponent character τ R
      (fun l m z => (η l + c) • out l m (z - 1) + D * out l m z - κ • out (l.1, l.2 + u) m z) := by
    have h := ordinaryFourierSolutionValue_add Y theta exponent character τ
      (ordinaryFourierSolutionValue_add Y theta exponent character τ hval
        (ordinaryFourierSolutionValue_smul Y theta exponent character τ c
          (ordinaryFourierSolutionValue_X_mul Y theta exponent character τ hout)))
      (ordinaryFourierSolutionValue_smul Y theta exponent character τ (-κ)
        (ordinaryFourierSolutionValue_shift Y theta exponent character τ (0, -u) hout))
    have hl : ∀ l : Λ × ℤ, l - (0, -u) = (l.1, l.2 + u) := fun l =>
      Prod.ext (sub_zero l.1) (sub_neg_eq_add l.2 u)
    refine Eq.mpr (congrArg₂ (OrdinaryFourierSolutionValue Y theta exponent character τ)
      (funext fun l => funext fun m => ?_) (funext fun l => funext fun m => funext fun z => ?_)) h
    · show _ = divisorVPrime Y theta exponent character b deg B cor η D τ v l m +
        c • (Polynomial.X * v l m) + -κ • v (l - (0, -u)) m
      rw [hl, neg_smul, ← sub_eq_add_neg]
    · show _ = η l • out l m (z - 1) + D * out l m z + c • out l m (z - 1) +
        -κ • out (l - (0, -u)) m z
      rw [hl, neg_smul, add_smul]
      abel
  have h := ordinaryFourierSolutionValue_unique_of_pole_cone Y theta exponent character hchar0 cone ρ
    hρpos hρfin hexp0 hexpZero hexpMem τ hτsupp hτ0 b deg hb v' R hv'
    (fun l m hl => hR0 l m (hsupp l m hl) (hv l m hl) (hv _ m hl)) hvlow' (fun l m => ?_) hodd'
    (fun l m h => hR0 l m (divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m h)
      (hodd l m h) (hodd _ m h)) _ hout' hRval
  · exact congrFun (congrFun h l) m
  · obtain ⟨lo, hlo⟩ := hlow l m
    obtain ⟨lo', hlo'⟩ := hvlow l m
    refine ⟨min lo (min lo' (lo' - u)), fun k hk => hR0 _ m (hlo k ?_) (hlo' k ?_) (hlo' _ ?_)⟩
    · exact lt_of_lt_of_le hk (min_le_left _ _)
    · exact lt_of_lt_of_le hk ((min_le_right _ _).trans (min_le_left _ _))
    · have h1 := lt_of_lt_of_le hk ((min_le_right _ _).trans (min_le_right _ _))
      show k + u < lo'
      omega

end HodgeAtoms
