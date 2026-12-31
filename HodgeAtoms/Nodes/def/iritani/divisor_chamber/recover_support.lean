module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data_exists
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import Mathlib.Tactic.Push

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- For normalized factors in a ranked monomial cone, support of the solution
in a smaller curve monoid forces both factors to have that support. -/
theorem ordinaryFourierSolutionValue_support_of_output
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (wt rk : L × (J →₀ ℕ) →+ ℤ)
    (hrk : ∀ g ∈ A, g ≠ 0 → 0 < rk g)
    (hexp0 : exponent 0 = 0) (hchar0 : character 0 = 1)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hexpne : ∀ d, d ≠ 0 → exponent d ≠ 0)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hwt : ∀ d, wt (exponent d, 0) = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (a : J) (ha : (0, Finsupp.single a 1) ∈ A)
    (C : AddSubmonoid L) (hC : ∀ d, exponent d ∈ C)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : τ 0 0 = 0) (hv : v 0 0 = 1)
    (hs : ∀ l m, (l,m) ∉ A ∨ (∃ j, Odd (theta j) ∧ 1 < m j) → τ l m = 0 ∧ v l m = 0)
    (hpar : ∀ l m (n : ℕ), (τ l m) n ≠ 0 → (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (hout : ∀ l m z, l ∉ C → out l m z = 0)
    (h : OrdinaryFourierSolutionValue Y theta exponent character τ v out) :
    ∀ l m, l ∉ C → τ l m = 0 ∧ v l m = 0 := by
  classical
  obtain ⟨N,b,deg,B,cor,hIn,_,_,_,hb,hd⟩ := exists_solutionData_of_homogeneous Y theta
    exponent character A hA wt rk hrk hexp0 hchar0 hexpMem hexpne hexpFibFinite hwt
  let t := fun l m => if l ∈ C then τ l m else 0
  let w := fun l m => if l ∈ C then v l m else 0
  have ht : t 0 0 = 0 := by simp [t, hτ]
  have hw : w 0 0 = Polynomial.C ((1 : ℂ) • (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :=
    by simp [w, hv]
  have hmask := ordinaryFourierSolutionValue_familyValue Y B cor b deg theta exponent character
    A hA hexpFibFinite hexpMem t w
    (fun l m hl => by simp [t, (hs l m (.inl hl)).1]) ht
    (fun l m hl => by simp [w, (hs l m (.inl hl)).2])
    (by
      intro l m n hn
      by_cases hl : l ∈ C
      · exact hpar l m n (by simpa [t,hl] using hn)
      · simp [t,hl] at hn) a ha hIn hb
  have hzero := ordinaryFourierSolutionValue_eq_zero_of_not_mem Y theta C exponent hC character
    t (fun l m hl => if_neg hl) w (fun l m hl => if_neg hl) _ hmask
  have he := OrdinaryFourierSolutionValue.eq_familyValue Y B cor hIn b deg hb theta exponent
    character A hA hexpMem (fun l m hl => (hs l m (.inl hl)).1)
      (fun l m hl => (hs l m (.inl hl)).2) h
  have hstep (n : ℕ) : ∀ (l : L) (m : J →₀ ℕ), (rk (l,m)).toNat = n →
      l ∉ C → τ l m = 0 ∧ v l m = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l m hn hl
      by_cases ha' : (l,m) ∉ A ∨ (∃ j, Odd (theta j) ∧ 1 < m j)
      · exact hs l m ha'
      push Not at ha'
      have hne : (l,m) ≠ 0 := fun h0 => hl (by rw [show l = 0 from congrArg Prod.fst h0]; exact C.zero_mem)
      have hp := hrk (l,m) ha'.1 hne
      have hlt (g : L × (J →₀ ℕ)) (_hg : g ∈ (familyTwist theta A hA).K)
          (hg : rk g < rk (l,m)) : τ g.1 g.2 = t g.1 g.2 ∧ v g.1 g.2 = w g.1 g.2 := by
        by_cases hgc : g.1 ∈ C
        · simp [t,w,hgc]
        have hgn : (rk g).toNat < n := by omega
        simpa only [t,w,if_neg hgc] using ih _ hgn g.1 g.2 rfl hgc
      have key (z : ℤ) := familyValue_triangular hd 1
        (τ := fun g => t g.1 g.2) (τ' := fun g => τ g.1 g.2)
        (v := fun g => w g.1 g.2) (v' := fun g => v g.1 g.2)
        ht hτ hw hne ⟨(familyTwist_mem_K theta A hA _).mpr ha'.1,
          (familyTwist_good theta A hA _).mpr ha'.2⟩ hlt z
      constructor
      · have h1 := key (-1)
        rw [← he, hout l m _ hl, hzero l m _ hl] at h1
        simpa [t,hl] using h1.symm
      · apply Polynomial.ext
        intro k
        have h1 := key (k : ℤ)
        rw [← he, hout l m _ hl, hzero l m _ hl] at h1
        simpa [w,hl] using h1.symm
  exact fun l m => hstep _ l m rfl

end HodgeAtoms
