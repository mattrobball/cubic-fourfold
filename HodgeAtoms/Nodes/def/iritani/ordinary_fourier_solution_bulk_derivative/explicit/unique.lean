module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.cone_order
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

/-- Two families without repeated odd variables with the same solution value agree, if every nonempty
set of indices in the union of their supports has a least element for an order in which the exponents
of the nonzero curve classes and of the bulk point are positive. -/
theorem ordinaryFourierSolutionValue_unique_of_order {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L) (hexp0 : exponent 0 = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hchar0 : character 0 = 1)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (ρ : L × (J →₀ ℕ) →+ Γ) (hexp : ∀ d, d ≠ 0 → 0 < ρ (exponent d, 0))
    (hτρ : ∀ l m, τ l m ≠ 0 → 0 < ρ (l, m))
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hodd' : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (hmin : ∀ U : Set (L × (J →₀ ℕ)), U.Nonempty →
      (∀ s ∈ U, v s.1 s.2 ≠ 0 ∨ v' s.1 s.2 ≠ 0) → ∃ s₀ ∈ U, ∀ s ∈ U, ρ s₀ ≤ ρ s)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y theta exponent character τ v' out) : v = v' := by
  have hD : v + (-1 : ℂ) • v' = fun _ _ => 0 := by
    refine ordinaryFourierSolutionValue_eq_zero_of_order Y ρ theta exponent hexp0 hexp character hchar0
      N b deg hb τ hτρ _ (fun l m h => ?_) (fun l m h => ?_) ?_
    · show v l m + (-1 : ℂ) • v' l m = 0
      rw [hodd l m h, hodd' l m h, smul_zero, add_zero]
    · obtain ⟨s₀, h₀, hle⟩ := hmin {s | v s.1 s.2 + (-1 : ℂ) • v' s.1 s.2 ≠ 0} ⟨(l, m), h⟩ (by
        intro s hs
        by_contra hne
        rw [not_or, not_not, not_not] at hne
        exact hs (by rw [hne.1, hne.2, smul_zero, add_zero]))
      exact ⟨s₀.1, s₀.2, h₀, fun l' m' h' => hle (l', m') h'⟩
    · have hsum := ordinaryFourierSolutionValue_add Y theta exponent character τ h
        (ordinaryFourierSolutionValue_smul Y theta exponent character τ (-1) h')
      convert hsum using 1
      funext l m z
      have h0 : ∀ x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ, 0 = x + (-1 : ℂ) • x :=
        fun x => by rw [neg_one_smul, add_neg_cancel]
      exact h0 (out l m z)
  funext l m
  have h := congrFun (congrFun hD l) m
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, neg_one_smul] at h
  exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)

/-- Two families over a cone with a positive weight and finite sublevel sets, without repeated odd
variables, agree if they have the same solution value. -/
theorem ordinaryFourierSolutionValue_unique_of_cone {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hchar0 : character 0 = 1)
    (cone : AddSubmonoid L) (φ : L →+ ℝ) (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l | l ∈ cone ∧ φ l ≤ B}.Finite)
    (hexp0 : exponent 0 = 0) (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpMem : ∀ d, exponent d ∈ cone)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l ∉ cone → τ l m = 0) (hτ00 : τ 0 0 = 0)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (v v' : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l ∉ cone → v l m = 0) (hv' : ∀ l m, l ∉ cone → v' l m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hodd' : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y theta exponent character τ v' out) : v = v' := by
  obtain ⟨ρ, hρpos, hρmin⟩ := exists_coneMonomialOrder (J := J) cone φ hφpos hφfin
  refine ordinaryFourierSolutionValue_unique_of_order Y theta exponent hexp0 character hchar0 τ b deg hb
    ρ (fun d hd => hρpos _ (hexpMem d) 0 fun h => hd (hexpZero d (congrArg Prod.fst h)))
    (fun l m h => ?_) v v' hodd hodd' (fun U hU hUA => hρmin U hU fun s hs => ?_) out h h'
  · refine hρpos l (by_contra fun hl => h (hτsupp l m hl)) m fun h0 => h ?_
    rw [show l = 0 from congrArg Prod.fst h0, show m = 0 from congrArg Prod.snd h0, hτ00]
  · exact by_contra fun hl => (hUA s hs).elim (fun h => h (hv _ _ hl)) fun h => h (hv' _ _ hl)

/-- Two families over a cone with a Laurent variable and bounded poles, without repeated odd
variables, agree if they have the same solution value. -/
theorem ordinaryFourierSolutionValue_unique_of_pole_cone {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ) (hchar0 : character 0 = 1)
    (cone : AddSubmonoid Λ) (ρ : Λ × (J →₀ ℕ) →+ ℝ)
    (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)
    (hexp0 : exponent 0 = 0) (hexpZero : ∀ d, d ≠ 0 → (exponent d).1 ≠ 0)
    (hexpMem : ∀ d, (exponent d).1 ∈ cone)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτsupp : ∀ l m, l.1 ∉ cone → τ l m = 0) (hτ0 : ∀ k : ℤ, k ≤ 0 → τ (0, k) 0 = 0)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (v v' : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m, l.1 ∉ cone → v l m = 0) (hv' : ∀ l m, l.1 ∉ cone → v' l m = 0)
    (hlow : ∀ l m, ∃ low : ℤ, ∀ k < low, v (l, k) m = 0)
    (hlow' : ∀ l m, ∃ low : ℤ, ∀ k < low, v' (l, k) m = 0)
    (hodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v l m = 0)
    (hodd' : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v' l m = 0)
    (out : Λ × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (h : OrdinaryFourierSolutionValue Y theta exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y theta exponent character τ v' out) : v = v' := by
  obtain ⟨ρ', hpos, hmin⟩ := exists_poleConeOrder cone ρ hρpos hρfin
  refine ordinaryFourierSolutionValue_unique_of_order Y theta exponent hexp0 character hchar0 τ b deg hb
    ρ' (fun d hd => hpos _ _ 0 (hexpMem d) (Or.inl (Or.inl (hexpZero d hd)))) ?_ v v' hodd hodd'
    (fun U hU hUA => hmin U hU (fun s hs => ?_) fun l m => ?_) out h h'
  · rintro ⟨l, k⟩ m hτ
    refine hpos l k m (by_contra fun hl => hτ (hτsupp _ m hl)) ?_
    by_contra h0
    rw [not_or, not_or, not_not, not_not, not_lt] at h0
    exact hτ (by rw [h0.1.1, h0.1.2]; exact hτ0 k h0.2)
  · exact by_contra fun hl => (hUA s hs).elim (fun h => h (hv _ _ hl)) fun h => h (hv' _ _ hl)
  · obtain ⟨lo, hlo⟩ := hlow l m
    obtain ⟨lo', hlo'⟩ := hlow' l m
    exact ⟨min lo lo', fun k hk hU => (hUA _ hU).elim
      (fun h => h (hlo k (lt_of_lt_of_le hk (min_le_left _ _))))
      fun h => h (hlo' k (lt_of_lt_of_le hk (min_le_right _ _)))⟩

end HodgeAtoms
