module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_value_linear
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_of_marked
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.unique
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- The value of `M(τ)v` obtained with the divisor equation for the constant coefficient of `τ` is
the convergent value of the undivided series, when the exponents lie in a linear cone. -/
theorem DivisorShiftedFourierSolutionValue.convergentValue
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {P J : Type} [AddCommGroup P] [LinearOrder J] [Nonempty J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap →+ P × ℤ)
    (Eff : AddSubmonoid P) (rk : P →+ ℤ)
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hEff : ∀ n : ℤ, {l | l ∈ Eff ∧ rk l ≤ n}.Finite)
    (hexpEff : ∀ d, (exponent d).1 ∈ Eff) (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (hexpFin : ∀ l : P, {d | (exponent d).1 = l}.Finite)
    (C : ℕ) (hexpC : ∀ d, -((C : ℤ) * rk (exponent d).1) ≤ (exponent d).2)
    (wt : (P × ℤ) × (J →₀ ℕ) →+ ℤ)
    (hwt : ∀ d, wt (exponent d, 0) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (δ : effectiveNumericalCurveClasses Y.structureMap → ℚ)
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ d)
    (hδ0 : δ 0 = 0) (c : ℂ)
    (τ : P × ℤ → (J →₀ ℕ) → HC) (v : P × ℤ → (J →₀ ℕ) → Polynomial HC)
    (out : P × ℤ → (J →₀ ℕ) → ℤ → HC)
    (hsupp : ∀ (l : P) (k : ℤ) (m : J →₀ ℕ),
      ¬ (l ∈ Eff ∧ -((C : ℤ) * (rk l + (m.degree : ℤ))) ≤ k) → τ (l, k) m = 0 ∧ v (l, k) m = 0)
    (hparity : ∀ l m n, (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * bulkDegree j)))
    (h : DivisorShiftedFourierSolutionValue Y bulkDegree exponent
      (c • (toC (DirectSum.of _ 2 ρ) : HC)) (fun d => c * (δ d : ℂ)) τ v out) :
    OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out := by
  obtain ⟨hτeq, mid, hmid, hout⟩ :=
    (divisorShiftedFourierSolutionValue_def Y bulkDegree exponent
      (c • (toC (DirectSum.of _ 2 ρ) : HC)) (fun d => c * (δ d : ℂ)) τ v out).mp h
  let τ0 : P × ℤ → (J →₀ ℕ) → HC :=
    fun l m => @ite HC (l = 0 ∧ m = 0)
      (@instDecidableAnd (l = 0) (m = 0)
        (Classical.propDecidable (l = 0)) inferInstance)
      (τ l m - c • (toC (DirectSum.of _ 2 ρ) : HC)) (τ l m)
  have hτ00 : τ0 0 0 = 0 := by
    dsimp only [τ0]
    rw [ite_eq_left ⟨rfl, rfl⟩, hτeq, sub_self]
  have hsupp0 : ∀ (l : P) (k : ℤ) (m : J →₀ ℕ),
      ¬ (l ∈ Eff ∧ -((C : ℤ) * (rk l + (m.degree : ℤ))) ≤ k) →
        τ0 (l, k) m = 0 ∧ v (l, k) m = 0 := by
    intro l k m hc
    obtain ⟨hτvanish, hv⟩ := hsupp l k m hc
    refine ⟨?_, hv⟩
    dsimp only [τ0]
    have hnot : ¬ ((l, k) = 0 ∧ m = 0) := by
      rintro ⟨hlk, hm⟩
      apply hc
      obtain ⟨hl, hk⟩ := Prod.ext_iff.mp hlk
      dsimp only at hl hk
      rw [hl, hk, hm]
      exact ⟨Eff.zero_mem, by simp⟩
    rw [ite_eq_right hnot, hτvanish]
  have hpar0 : ∀ l m n, (τ0 l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * bulkDegree j)) := by
    intro l m n hn
    by_cases h0 : l = 0 ∧ m = 0
    · have hzero : τ0 l m = 0 := by
        dsimp only [τ0]
        rw [ite_eq_left h0, h0.1, h0.2, hτeq, sub_self]
      exact absurd (by rw [hzero]; rfl) hn
    · have heq : τ0 l m = τ l m := by
        dsimp only [τ0]
        rw [ite_eq_right h0]
      rw [heq] at hn
      exact hparity l m n hn
  obtain ⟨mid2, parts, hmid2, hparts, hsum⟩ :=
    exists_markedFourierValue_of_linear_cone Y bulkDegree exponent Eff rk hrk hEff
      hexpEff hexp0 hexpFin C hexpC wt hwt ρ δ hδ hδ0 c τ0 v hτ00 hsupp0 hpar0
  have hτfun : (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) =>
        if l.2 = 0 then τ0 l.1 m else
        if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then
          (c • (toC (DirectSum.of _ 2 ρ) : HC)) else 0)
      = (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) =>
        if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then
          τ l.1 m else 0) := by
    funext l m
    by_cases h0 : l.1 = 0 ∧ m = 0
    · obtain ⟨hl, hm⟩ := h0
      rw [hl, hm]
      have hinner : (0 : P × ℤ) = 0 ∧ (0 : J →₀ ℕ) = 0 := ⟨rfl, rfl⟩
      rw [ite_eq_left hinner, hτ00, hτeq]
      by_cases hs : l.2 = 0
      · rw [ite_eq_left hs]
        have hnot1 : ¬ l.2 = (1 : ℕ) := by rw [hs]; decide
        rw [ite_eq_right hnot1]
      · rw [ite_eq_right hs]
        by_cases hs1 : l.2 = 1
        · have hcond1 : l.2 = 1 ∧ (0 : P × ℤ) = 0 ∧ (0 : J →₀ ℕ) = 0 :=
            ⟨hs1, rfl, rfl⟩
          rw [ite_eq_left hcond1, ite_eq_left hs1]
        · have hcond1 : ¬ (l.2 = 1 ∧ (0 : P × ℤ) = 0 ∧ (0 : J →₀ ℕ) = 0) :=
            fun h => hs1 h.1
          rw [ite_eq_right hcond1, ite_eq_right hs1]
    · have hτ0eq : τ0 l.1 m = τ l.1 m := by
        dsimp only [τ0]
        rw [ite_eq_right h0]
      have hinner : (if l.1 = 0 ∧ m = 0 then (1 : ℕ) else 0) = 0 := ite_eq_right h0
      have hcond : ¬ (l.2 = 1 ∧ l.1 = 0 ∧ m = 0) := fun h => h0 ⟨h.2.1, h.2.2⟩
      rw [hτ0eq, hinner]
      by_cases hs : l.2 = 0
      · simp only [ite_eq_left hs]
      · simp only [ite_eq_right hs, ite_eq_right hcond]
  have hparts_conv : OrdinaryFourierSolutionValue Y bulkDegree
      (fun d => (exponent d, (0 : ℕ))) (fun _ => 1)
      (fun l m => if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0)
      (fun l m => if l.2 = 0 then v l.1 m else 0) parts := by
    rw [← hτfun]
    exact hparts
  obtain ⟨M, b, deg, hdeg⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
  have hmid_eq : mid = mid2 :=
    ordinaryFourierSolutionValue_out_unique Y bulkDegree exponent
      (fun d => Complex.exp (c * (δ d : ℂ))) b deg hdeg τ0 v hmid hmid2
  let e : (P × ℤ) × ℕ →+ (P × ℤ) × ℤ :=
    { toFun := fun x => (x.1, (x.2 : ℤ))
      map_zero' := rfl
      map_add' := fun x y => Prod.ext rfl (Nat.cast_add x.2 y.2) }
  have he : Function.Injective e := by
    intro x y hxy
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    have h1 : x1 = y1 := congrArg Prod.fst hxy
    have h2 : (x2 : ℤ) = (y2 : ℤ) := congrArg Prod.snd hxy
    exact Prod.ext h1 (Int.ofNat_inj.mp h2)
  have hparts_ext := ordinaryFourierSolutionValue_extend Y bulkDegree
    (fun d => (exponent d, (0 : ℕ))) (fun _ => 1) e he hparts_conv
  have hexp_eq : (fun d => e (exponent d, (0 : ℕ))) =
      (fun d => (exponent d, (0 : ℤ))) := by
    funext d
    rfl
  let inner : (P × ℤ) → (J →₀ ℕ) → ℕ := fun x m =>
    @ite ℕ (x = 0 ∧ m = 0)
      (@instDecidableAnd (x = 0) (m = 0)
        (Classical.propDecidable (x = 0)) inferInstance)
      1 0
  have hτext : Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ))
      (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) =>
        if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0) 0
      = (fun (l : (P × ℤ) × ℤ) (m : J →₀ ℕ) =>
        if l.2 = ↑(inner l.1 m) then τ l.1 m else 0) := by
    funext l m
    rcases l with ⟨x, s⟩
    by_cases hs : 0 ≤ s
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hs
      rw [hn]
      have h1 : (x, (n : ℤ)) = e (x, n) := rfl
      rw [h1, Function.Injective.extend_apply he
        (fun l m => if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0)
        (0 : ((P × ℤ) × ℤ) → (J →₀ ℕ) → HC) (x, n)]
      rw [← h1]
      dsimp only [inner]
      by_cases h : x = 0 ∧ m = 0
      · simp only [ite_eq_left h, Int.ofNat_inj]
      · simp only [ite_eq_right h, Int.ofNat_inj]
    · have hnot : ¬ ∃ y : (P × ℤ) × ℕ, e y = (x, s) := by
        rintro ⟨y, hy⟩
        have hy2 : (y.2 : ℤ) = s := (Prod.ext_iff.mp hy).2
        have : (0 : ℤ) ≤ s := by
          rw [← hy2]
          exact Int.natCast_nonneg y.2
        exact hs this
      rw [Function.extend_apply' (f := (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)))
        (g := (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) =>
          if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0))
        (e' := (0 : ((P × ℤ) × ℤ) → (J →₀ ℕ) → HC)) (b := (x, s)) hnot]
      dsimp only
      have hcond : ¬ (s = ↑(inner x m)) := by
        intro h
        have : (0 : ℤ) ≤ s := by
          rw [h]
          exact Int.natCast_nonneg (inner x m)
        exact hs this
      rw [ite_eq_right hcond]
      rfl
  have hvext : Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ))
      (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) => if l.2 = 0 then v l.1 m else 0) 0
      = (fun (l : (P × ℤ) × ℤ) (m : J →₀ ℕ) =>
        if l.2 = 0 then v l.1 m else 0) := by
    funext l m
    rcases l with ⟨x, s⟩
    by_cases hs : 0 ≤ s
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hs
      rw [hn]
      have h1 : (x, (n : ℤ)) = e (x, n) := rfl
      rw [h1, Function.Injective.extend_apply he
        (fun l m => if l.2 = 0 then v l.1 m else 0)
        (0 : ((P × ℤ) × ℤ) → (J →₀ ℕ) → Polynomial HC) (x, n)]
      rw [← h1]
      simp only [Int.natCast_eq_zero]
    · have hnot : ¬ ∃ y : (P × ℤ) × ℕ, e y = (x, s) := by
        rintro ⟨y, hy⟩
        have hy2 : (y.2 : ℤ) = s := (Prod.ext_iff.mp hy).2
        have : (0 : ℤ) ≤ s := by
          rw [← hy2]
          exact Int.natCast_nonneg y.2
        exact hs this
      rw [Function.extend_apply' (f := (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)))
        (g := (fun (l : (P × ℤ) × ℕ) (m : J →₀ ℕ) => if l.2 = 0 then v l.1 m else 0))
        (e' := (0 : ((P × ℤ) × ℤ) → (J →₀ ℕ) → Polynomial HC)) (b := (x, s)) hnot]
      dsimp only
      have hneg : s < 0 := lt_of_not_ge hs
      rw [ite_eq_right (by omega : ¬ s = 0)]
      rfl
  have hmarked : OrdinaryFourierSolutionValue Y bulkDegree
      (fun d => (exponent d, (0 : ℤ))) (fun _ => 1)
      (fun (l : (P × ℤ) × ℤ) (m : J →₀ ℕ) =>
        if l.2 = ↑(inner l.1 m) then τ l.1 m else 0)
      (fun (l : (P × ℤ) × ℤ) (m : J →₀ ℕ) =>
        if l.2 = 0 then v l.1 m else 0)
      (Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)) parts 0) := by
    rw [← hexp_eq, ← hτext, ← hvext]
    exact hparts_ext
  have houtsum : ∀ (l : P × ℤ) (m : J →₀ ℕ) (z : ℤ),
      out l m z = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ •
        (c • (toC (DirectSum.of _ 2 ρ) : HC)) ^ k) * mid2 l m (z + (k : ℤ)) := by
    intro l m z
    rw [(hout l m z).2, hmid_eq]
  have hsZ : ∀ (l : P × ℤ) (m : J →₀ ℕ) (z : ℤ) (coordinate : HC →ₗ[ℂ] ℂ),
      HasSum (fun n : ℕ => coordinate
        ((Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)) parts 0)
          (l, (n : ℤ)) m z))
        (coordinate (out l m z)) := by
    intro l m z coordinate
    rw [houtsum l m z]
    have hfun : (fun n : ℕ => coordinate
        ((Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)) parts 0)
          (l, (n : ℤ)) m z))
        = (fun n : ℕ => coordinate (parts (l, n) m z)) := by
      funext n
      have hcomp : (Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)) parts 0)
          (l, (n : ℤ)) = parts (l, n) := by
        have hpt : (l, (n : ℤ)) = e (l, n) := rfl
        rw [hpt]
        exact Function.Injective.extend_apply he parts
          (0 : ((P × ℤ) × ℤ) → (J →₀ ℕ) → ℤ → HC) (l, n)
      rw [hcomp]
    rw [hfun]
    exact hsum l m z coordinate
  exact ordinaryFourierSolutionConvergentValue_of_marked Y bulkDegree exponent τ v out
    (Function.extend (e : ((P × ℤ) × ℕ) → ((P × ℤ) × ℤ)) parts 0) hmarked hsZ

#check @HodgeAtoms.DivisorShiftedFourierSolutionValue.convergentValue
#check @HodgeAtoms.ordinaryFourierSolutionConvergentValue_of_marked
#check @HodgeAtoms.exists_markedFourierValue_of_linear_cone

end HodgeAtoms
