module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
variable (B : (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)

local notation "MVa" => familyValue (familyTwist theta A hA)
  (novikovSeries theta A hA exponent character) (basisSolution Y B cor b deg) b

include hIn hb in
/-- On a bounded set of ranks the Taylor defect has a single polynomial input.
The order cutoff can depend on the exponent, since terms past either the cutoff
or the rank vanish. No infinite sum of polynomial inputs is required. -/
theorem exists_rankLocalTaylorInput
    (hexp : ∀ d, (exponent d, 0) ∈ A)
    (τ : L → (J →₀ ℕ) → HC) (hτ : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (base : L → (J →₀ ℕ) → ℤ → HC)
    (term : ℕ → L → (J →₀ ℕ) → ℤ → HC)
    (hbase : ∃ v : L → (J →₀ ℕ) → Polynomial HC, (∀ l m, ¬ ((l, m) ∈ A ∧ (familyTwist theta A hA).good (l, m)) →
      v l m = 0) ∧ OrdinaryFourierSolutionValue Y theta exponent character τ v base)
    (hterm : ∀ k : ℕ, 2 ≤ k → ∃ v : L → (J →₀ ℕ) → Polynomial HC,
      (∀ l m, ¬ ((l, m) ∈ A ∧ (familyTwist theta A hA).good (l, m)) → v l m = 0) ∧
      OrdinaryFourierSolutionValue Y theta exponent character τ v (term k))
    (rk : L × (J →₀ ℕ) →+ ℤ) (cut : L × (J →₀ ℕ) → ℕ)
    (hs : ∀ k l m z, term k l m z ≠ 0 → k ≤ cut (l, m) ∧ (k : ℤ) ≤ rk (l, m))
    (bound : ℤ) :
    ∃ r : L × (J →₀ ℕ) → Polynomial HC,
      (∀ g, ¬ (g ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good g) →
        r g = 0) ∧
      ∀ g, rk g ≤ bound → ∀ z,
        MVa (fun p => τ p.1 p.2) r g z = base g.1 g.2 z -
          ∑ k ∈ Finset.Icc 2 (cut g), (k.factorial : ℂ)⁻¹ • term k g.1 g.2 z := by
  classical
  have finiteStep (s : Finset ℕ) (h : ∀ i ∈ s, 2 ≤ i) :
      ∃ v : L → (J →₀ ℕ) → Polynomial HC,
        (∀ l m, ¬ ((l, m) ∈ A ∧ (familyTwist theta A hA).good (l, m)) → v l m = 0) ∧
        OrdinaryFourierSolutionValue Y theta exponent character τ v
          (fun l m z => base l m z - ∑ k ∈ s, (k.factorial : ℂ)⁻¹ • term k l m z) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, sub_zero] using hbase
    | @insert i s hi ih =>
      obtain ⟨v, hv, hval⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      obtain ⟨u, hu, hterm'⟩ := hterm i (h i (Finset.mem_insert_self _ _))
      have hsum := ordinaryFourierSolutionValue_add Y theta exponent character τ hval
        (ordinaryFourierSolutionValue_smul Y theta exponent character τ
          (-(i.factorial : ℂ)⁻¹) hterm')
      refine ⟨v + (-(i.factorial : ℂ)⁻¹) • u, ?_, ?_⟩
      · intro l m hm
        simp only [Pi.add_apply, Pi.smul_apply, hv l m hm, hu l m hm, smul_zero, add_zero]
      · convert hsum using 1
        funext l m z
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_insert hi, neg_smul, sub_eq_add_neg,
          neg_add_rev, add_assoc]
  obtain ⟨v, hv, hval⟩ := finiteStep (Finset.Icc 2 bound.toNat)
    fun _ hi => (Finset.mem_Icc.mp hi).1
  refine ⟨fun g => v g.1 g.2, fun g hg => hv _ _ fun h => hg
    ⟨(familyTwist_mem_K theta A hA g).mpr h.1, h.2⟩, ?_⟩
  rintro ⟨l,m⟩ hg z
  rw [← OrdinaryFourierSolutionValue.eq_familyValue Y B cor hIn b deg hb theta exponent
    character A hA hexp (τ := τ) (v := v) hτ (fun x n hn => hv x n fun h => hn h.1) hval l m z]
  dsimp only
  congr 1
  rcases le_total bound.toNat (cut (l,m)) with h | h
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
    intro k hk hn
    have h2 := (Finset.mem_Icc.mp hk).1
    rw [show term k l m z = 0 from by
      by_contra he
      have := (hs k l m z he).2
      exact hn (Finset.mem_Icc.mpr ⟨h2, by omega⟩), smul_zero]
  · symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h)
    intro k hk hn
    rw [show term k l m z = 0 from by
      by_contra he
      exact hn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (hs k l m z he).1⟩), smul_zero]

end HodgeAtoms
