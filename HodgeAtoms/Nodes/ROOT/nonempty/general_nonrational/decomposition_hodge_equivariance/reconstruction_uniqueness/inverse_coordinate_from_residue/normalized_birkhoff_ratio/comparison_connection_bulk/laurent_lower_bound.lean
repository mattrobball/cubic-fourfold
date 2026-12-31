module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Data.Finsupp.Single
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Set.Finite.Basic

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical

namespace HodgeAtoms

/-- Universal Laurent lower bound for sums `(ex' dd, 0) + φ + Λ₁.sum = ((d.val, k), m)`
with nonzero bulk-point evaluations: if `ρ` is an additive energy functional on
`Λ × (K →₀ ℕ)` that is nonnegative on `Wdeg`, positive off zero and has finite sublevel
sets, then for fixed `a`, `d` and `m` the loop degree `k` is bounded below uniformly over
all such decompositions with nonzero terms. -/
theorem slice_bulk_laurent_lower_bound
    {Λ K : Type} [AddCommGroup Λ] [LinearOrder K] [Fintype K]
    (Wdeg : AddSubmonoid Λ)
    (ρ : (Λ × (K →₀ ℕ)) →+ ℝ)
    (hρnn : ∀ l m, l ∈ Wdeg → 0 ≤ ρ (l, m))
    (hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {q : Λ × (K →₀ ℕ) | q.1 ∈ Wdeg ∧ ρ q ≤ B}.Finite)
    (Y : SmoothProjectiveComplexVariety)
    (ex' : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (τ' : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (bound' : Λ → (K →₀ ℕ) → ℕ)
    (hexM : ∀ dd, (ex' dd).1 ∈ Wdeg)
    (hexL : ∀ dd, -((bound' (ex' dd).1 0 : ℕ) : ℤ) ≤ (ex' dd).2)
    (hτs : ∀ l m, l.1 ∉ Wdeg → τ' l m = 0)
    (hτl : ∀ l m k, k < -((bound' l m : ℕ) : ℤ) → τ' (l, k) m = 0)
    (hτo : ∀ k ≤ 0, τ' (0, k) 0 = 0) :
    ∀ (a : K) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ))),
          (ex' dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          τ' φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τ' y.1 y.2 ≠ 0) → False := by
  intro a d m
  let Btot : ℝ := ρ (d.val, m + Finsupp.single a 1)
  let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
  let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
  let Bmax : ℕ := Fset.sup (fun q => bound' q.1 q.2)
  have hBmax_le : ∀ q ∈ Fset, bound' q.1 q.2 ≤ Bmax :=
    fun q hq => Finset.le_sup (f := fun q => bound' q.1 q.2) hq
  let M0 : ℕ := if hne : Fnz.Nonempty then
    let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
    Nat.floor (Btot / ε) + 1
  else 0
  refine ⟨-(((M0 + 2 : ℕ) : ℤ) * (Bmax : ℤ)), fun k hk dd φ Λ₁ hsum hφ hΛ => ?_⟩
  have hφW : φ.1.1 ∈ Wdeg := by by_contra h; exact hφ (hτs _ _ h)
  have hΛW : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg := fun y hy => by
    by_contra h; exact hΛ y hy (hτs _ _ h)
  have hsum1 : (ex' dd).1 + φ.1.1 + (Λ₁.map fun y => y.1.1).sum = d.val := by
    have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
    have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
        ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
      intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
    simpa [hL] using h1
  have hsum2 : (ex' dd).2 + φ.1.2 + (Λ₁.map fun y => y.1.2).sum = k := by
    have h2 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) hsum
    have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
        ys.sum.1.2 = (ys.map fun y => y.1.2).sum := by
      intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
    simpa [hL] using h2
  have hsumM : (φ.2 + Finsupp.single a 1) + (Λ₁.map fun y => y.2).sum =
      m + Finsupp.single a 1 := by
    have h3 := congrArg Prod.snd hsum
    have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), ys.sum.2 = (ys.map fun y => y.2).sum := by
      intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
    have h3' : φ.2 + (Λ₁.map fun y => y.2).sum = m := by simpa [hL] using h3
    rw [← h3']; abel
  have hρ_sum : ρ ((ex' dd).1, 0) + ρ (φ.1.1, φ.2 + Finsupp.single a 1) +
      (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
    have hadd_p : ((ex' dd).1, (0 : K →₀ ℕ)) + (φ.1.1, φ.2 + Finsupp.single a 1) +
        (Λ₁.map fun y => (y.1.1, y.2)).sum = (d.val, m + Finsupp.single a 1) := by
      have hL1 : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
          (ys.map fun y => (y.1.1, y.2)).sum =
            ((ys.map fun y => y.1.1).sum, (ys.map fun y => y.2).sum) := by
        intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
      rw [hL1]; exact Prod.ext hsum1 (by simpa using hsumM)
    dsimp only [Btot]; rw [← hadd_p, map_add, map_add]
    congr 1
    have hLm : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
        ρ (ys.map fun y => (y.1.1, y.2)).sum =
          (ys.map fun y => ρ (y.1.1, y.2)).sum := by
      intro ys; induction ys with
      | nil => simp
      | cons y ys ih => simp [List.sum_cons, map_add, ih]
    exact (hLm Λ₁).symm
  have hΛ_nn : ∀ y ∈ Λ₁, 0 ≤ ρ (y.1.1, y.2) := fun y hy => hρnn _ _ (hΛW y hy)
  have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr; exact hΛ_nn y hy
  have hφnn : 0 ≤ ρ (φ.1.1, φ.2 + Finsupp.single a 1) :=
    hρnn φ.1.1 (φ.2 + Finsupp.single a 1) hφW
  have hddnn : 0 ≤ ρ ((ex' dd).1, 0) := hρnn (ex' dd).1 0 (hexM dd)
  have hdd_F : ((ex' dd).1, (0 : K →₀ ℕ)) ∈ Fset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hexM dd, by linarith [hρ_sum, hφnn, hΛ_sum_nn]⟩
  have hφ_F : (φ.1.1, φ.2 + Finsupp.single a 1) ∈ Fset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hφW, by linarith [hρ_sum, hddnn, hΛ_sum_nn]⟩
  have hΛ_F : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fset := fun y hy =>
    (Set.Finite.mem_toFinset _).mpr ⟨hΛW y hy, by
      have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
        List.single_le_sum (fun r hr => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr; exact hΛ_nn z hz)
          _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      linarith [hρ_sum, hddnn, hφnn, hle]⟩
  let nzCount : ℕ := (Λ₁.filter fun y =>
    decide ((y.1.1, y.2) ≠ (0 : Λ × (K →₀ ℕ)))).length
  have hnz_le : nzCount ≤ M0 := by
    by_cases hne : Fnz.Nonempty
    · have hε_pos : 0 < (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne) := by
        obtain ⟨q, hq, hqe⟩ :=
          Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
        rw [← hqe]
        have hqF := Finset.mem_filter.mp hq
        have hqW := ((Set.Finite.mem_toFinset _).mp hqF.1).1
        exact hρpos q.1 q.2 hqW (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
      let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
      have hsum_ge : (nzCount : ℝ) * ε ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum := by
        have haux : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
            (∀ y ∈ ys, (y.1.1, y.2) ∈ Fset) →
            (((ys.filter fun y => decide ((y.1.1, y.2) ≠ 0)).length : ℕ) : ℝ) * ε ≤
              (ys.map fun y => ρ (y.1.1, y.2)).sum := by
          intro ys
          induction ys with
          | nil => intro _; simp
          | cons y ys ih =>
            intro hall
            have hyF := hall y (List.mem_cons_self ..)
            have ih' := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases hynz : (y.1.1, y.2) ≠ 0
            · rw [decide_eq_true hynz]
              simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
                one_mul]
              have hyε : ε ≤ ρ (y.1.1, y.2) :=
                Finset.min'_le _ _ (Finset.mem_image.mpr
                  ⟨(y.1.1, y.2), Finset.mem_filter.mpr ⟨hyF, hynz⟩, rfl⟩)
              linarith
            · rw [decide_eq_false hynz]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hynn : 0 ≤ ρ (y.1.1, y.2) :=
                hρnn _ _ ((Set.Finite.mem_toFinset _).mp hyF).1
              linarith
        exact haux Λ₁ hΛ_F
      have hle_B : (nzCount : ℝ) * ε ≤ Btot := by
        have h1 : 0 ≤ ρ ((ex' dd).1, 0) := hρnn (ex' dd).1 0 (hexM dd)
        have h2 : 0 ≤ ρ (φ.1.1, φ.2 + Finsupp.single a 1) :=
          hρnn φ.1.1 (φ.2 + Finsupp.single a 1) hφW
        linarith
      have hdiv_le : (nzCount : ℝ) ≤ Btot / ε := (le_div_iff₀ hε_pos).mpr hle_B
      dsimp only [ε] at hdiv_le
      dsimp only [M0]
      rw [dite_eq_left hne]
      have hnat : nzCount ≤
          Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) :=
        Nat.le_floor hdiv_le
      omega
    · have hzero : nzCount = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy hdec
        have hynz : (y.1.1, y.2) ≠ 0 := of_decide_eq_true hdec
        exact hne ⟨(y.1.1, y.2), Finset.mem_filter.mpr ⟨hΛ_F y hy, hynz⟩⟩
      omega
  have hΛ_k_ge : -((nzCount : ℤ) * (Bmax : ℤ)) ≤ (Λ₁.map fun y => y.1.2).sum := by
    have haux : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ ys, τ' y.1 y.2 ≠ 0) →
        (∀ y ∈ ys, (y.1.1, y.2) ∈ Fset) →
        -(((ys.filter fun y => decide ((y.1.1, y.2) ≠ 0)).length : ℤ) * (Bmax : ℤ)) ≤
          (ys.map fun y => y.1.2).sum := by
      intro ys
      induction ys with
      | nil => intro _ _; simp
      | cons y ys ih =>
        intro hτy hFy
        have ih' := ih (fun z hz => hτy z (List.mem_cons_of_mem y hz))
          (fun z hz => hFy z (List.mem_cons_of_mem y hz))
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hynz : (y.1.1, y.2) ≠ 0
        · rw [decide_eq_true hynz]
          simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hge_y : -(Bmax : ℤ) ≤ y.1.2 := by
            have hb : bound' y.1.1 y.2 ≤ Bmax :=
              hBmax_le (y.1.1, y.2) (hFy y (List.mem_cons_self ..))
            by_contra hlt
            exact hτy y (List.mem_cons_self ..) (hτl y.1.1 y.2 y.1.2 (by omega))
          linarith
        · rw [decide_eq_false hynz]; simp only [Bool.false_eq_true, ↓reduceIte]
          push Not at hynz
          have hy1 : y.1.1 = 0 := congrArg Prod.fst hynz
          have hy2 : y.2 = 0 := congrArg Prod.snd hynz
          have hyk : 0 < y.1.2 := by
            by_contra hle; push Not at hle
            exact hτy y (List.mem_cons_self ..) (by
              rw [show y.1 = (0, y.1.2) from Prod.ext hy1 rfl, hy2]
              exact hτo y.1.2 hle)
          linarith
    exact haux Λ₁ hΛ hΛ_F
  have hdd_k_ge : -(Bmax : ℤ) ≤ (ex' dd).2 := by
    have hb : bound' (ex' dd).1 0 ≤ Bmax := hBmax_le ((ex' dd).1, 0) hdd_F
    have hl := hexL dd
    omega
  have hφ_k_ge : -(Bmax : ℤ) ≤ φ.1.2 := by
    have hb : bound' φ.1.1 (φ.2 + Finsupp.single a 1) ≤ Bmax :=
      hBmax_le (φ.1.1, φ.2 + Finsupp.single a 1) hφ_F
    by_contra hlt
    exact hφ (hτl φ.1.1 (φ.2 + Finsupp.single a 1) φ.1.2 (by omega))
  have hmul_le : (nzCount : ℤ) * (Bmax : ℤ) ≤ (M0 : ℤ) * (Bmax : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hnz_le) (Int.natCast_nonneg Bmax)
  have hsum_lb : -(((M0 + 2 : ℕ) : ℤ) * (Bmax : ℤ)) ≤ k := by
    rw [← hsum2]; push_cast; linarith
  omega

end HodgeAtoms
