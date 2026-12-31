module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
set_option quotPrecheck false in
local notation "Hc" => integerDegreePart ℂ
  (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))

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

local notation "MV" => familyValue (familyTwist theta A hA)
local notation "MVa" => familyValue (familyTwist theta A hA)
  (novikovSeries theta A hA exponent character) (basisSolution Y B cor b deg) b

include hIn hb in
/-- For a pair `(τ, v)`, the family `z ∂_ε M(τ)v - z² ∂_s² M(τ)v` for two even variables `s` and `ε`
is of the form `M(τ)r` with `r` polynomial in `z`, after multiplication by the monomial of `2 e₀`.
Here `E` and `S` are the Novikov monomials and the fundamental solution on the basis. -/
theorem exists_heat_derivative
    (hchar0 : character 0 = 1)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (hexpZero : ∀ d, exponent d = 0 → d = 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (wtL : L →+ ℤ) (hwtLeven : ∀ l, Even (wtL l))
    (hwtL : ∀ d, wtL (exponent d) = 2 *
      numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d)
    (wt : L × (J →₀ ℕ) →+ ℤ)
    (hwt : ∀ l m, wt (l, m) = wtL l + m.sum fun j e => (e : ℤ) * theta j)
    (s ε : J) (hs : theta s = 0) (hε : ¬ Odd (theta ε)) (hsA : (0, Finsupp.single s 1) ∈ A)
    (e₀ : L) (he₀ : wtL e₀ = -2)
    (hAs : ∀ l m, (l - e₀, m + Finsupp.single s 1) ∈ A → (l, m) ∈ A)
    (hAε : ∀ l m, (l - (e₀ + e₀), m + Finsupp.single ε 1) ∈ A → (l, m) ∈ A)
    (E : effectiveNumericalCurveClasses Y.structureMap → TwistSeries (familyTwist theta A hA))
    (hE : E = novikovSeries theta A hA exponent character)
    (S : Fin N → effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ) → ℕ → HC)
    (hS : S = basisSolution Y B cor b deg)
    (c : ℂ) (τ : L × (J →₀ ℕ) → HC) (v : L × (J →₀ ℕ) → Polynomial HC)
    (hp : FactorPair (familyTwist theta A hA) Hc wt c τ v) :
    ∃ r : L × (J →₀ ℕ) → Polynomial HC,
      (∀ g, ¬ (g ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good g) → r g = 0) ∧
      ∀ g z, MV E S b τ r (g + (e₀ + e₀, 0)) z =
        ((g.2 ε : ℂ) + 1) • MV E S b τ v (g + (0, Finsupp.single ε 1)) (z - 1) -
          (((g.2 s : ℂ) + 1) * ((g.2 s : ℂ) + 2)) •
            MV E S b τ v (g + (0, Finsupp.single s 1) + (0, Finsupp.single s 1)) (z - 2) := by
  subst hE hS
  have hsodd : ¬ Odd (theta s) := by
    rw [hs]
    decide
  have hT : ∀ l m, ((l, m) ∈ A ∧ ∀ j, Odd (theta j) → m j ≤ 1) ↔
      ((l, m) ∈ (familyTwist theta A hA).K ∧ (familyTwist theta A hA).good (l, m)) := fun l m => by
    rw [familyTwist_mem_K, familyTwist_good]
  let τ' : L → (J →₀ ℕ) → HC := fun l m => τ (l, m)
  let v₀ : L → (J →₀ ℕ) → Polynomial HC := fun l m => v (l, m)
  have hτsupp : ∀ l m, (l, m) ∉ A → τ' l m = 0 := fun l m h =>
    hp.tau_supp _ fun h' => h ((hT l m).mpr h').1
  have hvsupp : ∀ l m, (l, m) ∉ A → v₀ l m = 0 := fun l m h =>
    hp.v_supp _ fun h' => h ((hT l m).mpr h').1
  have hτodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → τ' l m = 0 := fun l m ⟨j, hj, hlt⟩ =>
    hp.tau_supp _ fun h' => absurd (((hT l m).mpr h').2 j hj) (not_le.mpr hlt)
  have hvodd : ∀ l m, (∃ j, Odd (theta j) ∧ 1 < m j) → v₀ l m = 0 := fun l m ⟨j, hj, hlt⟩ =>
    hp.v_supp _ fun h' => absurd (((hT l m).mpr h').2 j hj) (not_le.mpr hlt)
  have htauW : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ' l m) n ≠ 0 →
      (n : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 2 := fun l m n hn => by
    have h1 := mem_integerDegreePart.mp (hp.tau_mem (l, m)) n hn
    rw [hwt] at h1
    omega
  have hvW : ∀ (l : L) (m : J →₀ ℕ) (k n : ℕ), ((v₀ l m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + wtL l + (m.sum fun j e => (e : ℤ) * theta j) = 0 :=
    fun l m k n hn => by
      have h1 := mem_integerDegreePart.mp (hp.v_mem (l, m) k) n hn
      rw [hwt] at h1
      omega
  have hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ' l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)) := fun l m n hn => by
    have h1 := htauW l m n hn
    obtain ⟨q, hq⟩ := hwtLeven l
    rw [← Int.odd_coe_nat, Int.odd_iff, Int.odd_iff]
    omega
  have hder := fun w out h1 h2 h3 h4 => ordinaryFourierSolutionBulkDerivative Y theta exponent
    character A τ' w out hchar0 hcharAdd hexpAdd hexpZero hexpFibFinite hexpMem hA hτsupp h1
    hp.tau_zero hτodd h2 hparity h3 wtL hwtL htauW h4
  have hval := fun w out hw h => OrdinaryFourierSolutionValue.eq_familyValue Y B cor hIn b deg hb
    theta exponent character A hA hexpMem (τ := τ') (v := w) (out := out) hτsupp hw h
  have hout := ordinaryFourierSolutionValue_familyValue Y B cor b deg theta exponent character A hA
    hexpFibFinite hexpMem τ' v₀ hτsupp hp.tau_zero hvsupp hparity s hsA hIn hb
  -- the derivative in `ε`
  obtain ⟨wε, hε1, hε2, -, -⟩ := hder v₀ _ hvsupp hvodd hout hvW ε
  -- the two derivatives in `s`
  obtain ⟨ws, hs1, hs2, hs3, hs4⟩ := hder v₀ _ hvsupp hvodd hout hvW s
  have hs1' := ordinaryFourierSolutionValue_shift Y theta exponent character τ' e₀ hs1
  obtain ⟨wss, ht1, ht2, -, -⟩ := hder (fun l => ws (l - e₀)) _
    (fun l m h => hs2 (l - e₀) m fun h' => h (hAs l m h')) (fun l m h => hs4 (l - e₀) m h) hs1'
    (fun l m k n hn => by
      have h1 := hs3 (l - e₀) m k n hn
      rw [map_sub, he₀, hs] at h1
      omega) s
  have hε' := ordinaryFourierSolutionValue_shift Y theta exponent character τ' (e₀ + e₀) hε1
  have ht' := ordinaryFourierSolutionValue_shift Y theta exponent character τ' e₀ ht1
  have hsum := ordinaryFourierSolutionValue_add Y theta exponent character τ' hε'
    (ordinaryFourierSolutionValue_smul Y theta exponent character τ' (-1) ht')
  let w : L → (J →₀ ℕ) → Polynomial HC :=
    (fun l => wε (l - (e₀ + e₀))) + (-1 : ℂ) • fun l => wss (l - e₀)
  have hwA : ∀ l m, (l, m) ∉ A → w l m = 0 := by
    intro l m h
    show wε (l - (e₀ + e₀)) m + (-1 : ℂ) • wss (l - e₀) m = 0
    rw [hε2 _ _ fun h' => h (hAε l m h'), ht2 _ _ fun h' => h (hAs l m h'), smul_zero, add_zero]
  have hMV0 : ∀ (v : L × (J →₀ ℕ) → Polynomial HC) (l : L) (m : J →₀ ℕ),
      (¬ ∀ j, Odd (theta j) → m j ≤ 1) → ∀ z, MVa τ v (l, m) z = 0 := fun v l m h z =>
    familyValue_eq_zero _ _ _ _ _ _ (fun h' => h ((hT l m).mpr h').2) z
  -- the polynomial family, cut down to the admissible monomials
  let r : L × (J →₀ ℕ) → Polynomial HC := fun g =>
    if ∀ j, Odd (theta j) → g.2 j ≤ 1 then w g.1 g.2 else 0
  have hr : ∀ g z, MVa τ r g z = MVa τ (fun g => w g.1 g.2) g z := by
    intro g z
    have hof : ∀ k t, TwistSeries.ofFun (familyTwist theta A hA) (fun g => b.repr ((r g).coeff k) t) =
        TwistSeries.ofFun (familyTwist theta A hA) fun g => b.repr ((w g.1 g.2).coeff k) t := by
      intro k t
      refine TwistSeries.ext_of_mem fun q h1 h2 => ?_
      rw [TwistSeries.ofFun_coeff, TwistSeries.ofFun_coeff, ite_eq_left ⟨h1, h2⟩,
        ite_eq_left ⟨h1, h2⟩]
      rw [show r q = w q.1 q.2 from ite_eq_left ((familyTwist_good theta A hA q).mp h2)]
    rw [familyValue_def, familyValue_def]
    simp only [hof]
  refine ⟨r, fun g hg => ?_, ?_⟩
  · show (if ∀ j, Odd (theta j) → g.2 j ≤ 1 then w g.1 g.2 else 0) = 0
    by_cases h : ∀ j, Odd (theta j) → g.2 j ≤ 1
    · rw [ite_eq_left h]
      exact hwA _ _ fun h' => hg ((hT g.1 g.2).mp ⟨h', h⟩)
    · exact ite_eq_right h
  rintro ⟨l, m⟩ z
  have hgood : ∀ a, ¬ Odd (theta a) → ∀ m : J →₀ ℕ,
      ((∀ j, Odd (theta j) → (m + Finsupp.single a 1 : J →₀ ℕ) j ≤ 1) ↔ ∀ j, Odd (theta j) → m j ≤ 1) := by
    intro a ha m
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (show j ≠ a from fun h => ha (h ▸ hj)),
      add_zero]
  rw [hr, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero,
    add_zero, ← hval w _ hwA hsum]
  dsimp only
  by_cases hm : ∀ j, Odd (theta j) → m j ≤ 1
  swap
  · rw [hMV0 v l _ fun h => hm ((hgood ε hε m).mp h),
      hMV0 v l _ fun h => hm ((hgood s hsodd m).mp ((hgood s hsodd _).mp h)), smul_zero, smul_zero,
      sub_zero, hval w _ hwA hsum]
    exact hMV0 _ _ _ hm z
  have h1 := fourierLeftBulkCoefficient_of_even theta ε hε m hm
  have h2 := fourierLeftBulkCoefficient_of_even theta s hsodd m hm
  have h3 := fourierLeftBulkCoefficient_of_even theta s hsodd (m + Finsupp.single s 1)
    ((hgood s hsodd m).mpr hm)
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
  show fourierLeftBulkCoefficient theta ε m •
      MVa τ v (l + (e₀ + e₀) - (e₀ + e₀), m + Finsupp.single ε 1) (z - 1) +
    (-1 : ℂ) • (fourierLeftBulkCoefficient theta s m •
      (fourierLeftBulkCoefficient theta s (m + Finsupp.single s 1) •
        MVa τ v (l + (e₀ + e₀) - e₀ - e₀, m + Finsupp.single s 1 + Finsupp.single s 1)
          (z - 1 - 1))) = _
  rw [h1, h2, h3, add_sub_cancel_right, show l + (e₀ + e₀) - e₀ - e₀ = l by abel,
    show z - 1 - 1 = z - 2 by ring, sub_eq_add_neg, neg_one_smul, ← Int.cast_smul_eq_zsmul ℂ,
    ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  push_cast
  rw [show ((m s : ℂ) + 1) * ((m s : ℂ) + 1 + 1) = ((m s : ℂ) + 1) * ((m s : ℂ) + 2) by ring]
  exact (sub_eq_add_neg _ _).symm

end HodgeAtoms
