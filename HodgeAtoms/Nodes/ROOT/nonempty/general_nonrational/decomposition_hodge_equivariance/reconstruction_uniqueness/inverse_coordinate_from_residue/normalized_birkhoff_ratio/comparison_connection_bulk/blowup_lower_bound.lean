module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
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

/-- Blowup Laurent lower bound for sums `(exY dd, 0) + φ + Λ₁.sum = ((d.val, k), m)`
gated by a nonzero ordinary quantum product `bulkProdOrd`: if `ρ` is an additive energy
functional on `Λ × (K →₀ ℕ)` that is nonnegative on `Wdeg`, positive off zero and has
finite sublevel sets, `τ'` is supported on nonzero pairs in `Wdeg` with `ℤ`-degree bounded
below by `-Nbound`, and nonzero `bulkProdOrd` products enforce the ramified weight lower
bound `hdd_lb_of_prod` on `(exY dd).2`, then for fixed `a`, `o`, `α`, `d` and `m` the loop
degree `k` is bounded below uniformly over all such decompositions. -/
theorem slice_bulk_blowup_lower_bound
    {Λ K : Type} [AddCommGroup Λ]
    (Wdeg : AddSubmonoid Λ)
    (gr : Λ →+ ℤ)
    (ρ : (Λ × (K →₀ ℕ)) →+ ℝ)
    (hρnn : ∀ l m, l ∈ Wdeg → 0 ≤ ρ (l, m))
    (hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
    (hρfin : ∀ B : ℝ, {q : Λ × (K →₀ ℕ) | q.1 ∈ Wdeg ∧ ρ q ≤ B}.Finite)
    (Y : SmoothProjectiveComplexVariety)
    {nY : ℕ}
    (cY : Module.Basis (Fin nY) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (dY : Fin nY → ℕ)
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (r : ℤ)
    (Dmax : ℕ)
    (exY : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexY_mem : ∀ dd, (exY dd).1 ∈ Wdeg)
    (Nbound : Λ → (K →₀ ℕ) → ℕ)
    (hdd_lb_of_prod : ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
      (P₁ : Fin nY →₀ ℕ) (i₀ α o : Fin nY) (Wmin : ℤ) (Lmax : ℕ),
      Wmin ≤ gr (exY dd).1 →
      (P₁.toMultiset.sort (· ≤ ·)).length ≤ Lmax →
      cY.repr (bulkProdOrd Y cY (fun j => decide (dY j % 2 = 1)) BY corY
        (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 →
      Wmin - (2 * (Dmax : ℤ) + (Lmax : ℤ) * (Dmax : ℤ)) ≤
        (exY dd).2 * (if Even r then (2 : ℤ) else 1))
    (τ' : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ' : ∀ l m k, τ' (l, k) m ≠ 0 →
      l ∈ Wdeg ∧ (l, m) ≠ 0 ∧ -((Nbound l m : ℕ) : ℤ) ≤ k) :
    ∀ (a : K) (o α : Fin nY) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin nY →₀ ℕ) (i₀ : Fin nY),
          (exY dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          τ' φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τ' y.1 y.2 ≠ 0) →
          cY.repr (bulkProdOrd Y cY (fun j => decide (dY j % 2 = 1)) BY corY
            (cY i₀) (decide (dY i₀ % 2 = 1)) (cY α) dd P₁) o ≠ 0 → False := by
  intro a o α d m
  let Btot : ℝ := ρ (d.val, m + Finsupp.single a 1)
  let Fset : Finset (Λ × (K →₀ ℕ)) := (hρfin Btot).toFinset
  let Fnz : Finset (Λ × (K →₀ ℕ)) := Fset.filter (fun q => q ≠ 0)
  let Bmax : ℕ := Fset.sup (fun q => Nbound q.1 q.2)
  let Wmin : ℤ := if hne : Fset.Nonempty then
    (Fset.image fun q => gr q.1).min' (Finset.image_nonempty.mpr hne) else 0
  let M0 : ℕ := if hne : Fnz.Nonempty then
    Nat.floor (Btot / (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)) + 1 else 0
  let Kdd : ℤ := min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ)))
  refine ⟨Kdd - (((M0 + 1 : ℕ) : ℤ) * (Bmax : ℤ)),
    fun k hk dd φ Λ₁ P₁ i₀ hsum hlen hφ hΛ hrep => ?_⟩
  have hφA := hτ' φ.1.1 (φ.2 + Finsupp.single a 1) φ.1.2 hφ
  have hΛA : ∀ y ∈ Λ₁, y.1.1 ∈ Wdeg ∧ (y.1.1, y.2) ≠ 0 ∧ -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2 :=
    fun y hy => hτ' y.1.1 y.2 y.1.2 (hΛ y hy)
  have hsum1 : (exY dd).1 + φ.1.1 + (Λ₁.map fun y => y.1.1).sum = d.val := by
    have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
    have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
        ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
      intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
    simpa [hL] using h1
  have hsum2 : (exY dd).2 + φ.1.2 + (Λ₁.map fun y => y.1.2).sum = k := by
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
  have hρ_sum : ρ ((exY dd).1, 0) + ρ (φ.1.1, φ.2 + Finsupp.single a 1) +
      (Λ₁.map fun y => ρ (y.1.1, y.2)).sum = Btot := by
    have hadd_p : ((exY dd).1, (0 : K →₀ ℕ)) + (φ.1.1, φ.2 + Finsupp.single a 1) +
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
  have hΛ_sum_nn : 0 ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hρnn y.1.1 y.2 (hΛA y hy).1
  have hφnn : 0 ≤ ρ (φ.1.1, φ.2 + Finsupp.single a 1) :=
    hρnn φ.1.1 (φ.2 + Finsupp.single a 1) hφA.1
  have hddnn : 0 ≤ ρ ((exY dd).1, 0) := hρnn (exY dd).1 0 (hexY_mem dd)
  have hdd_F : ((exY dd).1, (0 : K →₀ ℕ)) ∈ Fset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hexY_mem dd, by linarith⟩
  have hφ_F : (φ.1.1, φ.2 + Finsupp.single a 1) ∈ Fset :=
    (Set.Finite.mem_toFinset _).mpr ⟨hφA.1, by linarith⟩
  have hφ_Fnz : (φ.1.1, φ.2 + Finsupp.single a 1) ∈ Fnz :=
    Finset.mem_filter.mpr ⟨hφ_F, hφA.2.1⟩
  have hΛ_Fnz : ∀ y ∈ Λ₁, (y.1.1, y.2) ∈ Fnz := fun y hy =>
    Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨(hΛA y hy).1, by
        have hle : ρ (y.1.1, y.2) ≤ (Λ₁.map fun z => ρ (z.1.1, z.2)).sum :=
          List.single_le_sum (fun x hx => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
            exact hρnn z.1.1 z.2 (hΛA z hz).1)
            _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
        linarith⟩, (hΛA y hy).2.1⟩
  have hlen_M0 : Λ₁.length ≤ M0 := by
    have hne : Fnz.Nonempty := ⟨_, hφ_Fnz⟩
    let ε : ℝ := (Fnz.image ρ).min' (Finset.image_nonempty.mpr hne)
    have hε_pos : 0 < ε := by
      obtain ⟨q, hq, hqe⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Fnz.image ρ) (Finset.image_nonempty.mpr hne))
      dsimp only [ε]
      rw [← hqe]
      have hqF := Finset.mem_filter.mp hq
      exact hρpos q.1 q.2 ((Set.Finite.mem_toFinset _).mp hqF.1).1
        (by by_contra h; push Not at h; exact hqF.2 (Prod.ext h.1 h.2))
    have hsum_ge : (Λ₁.length : ℝ) * ε ≤ (Λ₁.map fun y => ρ (y.1.1, y.2)).sum := by
      have haux : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ ys, (y.1.1, y.2) ∈ Fnz) →
          (ys.length : ℝ) * ε ≤ (ys.map fun y => ρ (y.1.1, y.2)).sum := by
        intro ys; induction ys with
        | nil => intro _; simp
        | cons y ys ih =>
          intro hall
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            List.map_cons, List.sum_cons]
          have h1 : ε ≤ ρ (y.1.1, y.2) :=
            Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hall y (List.mem_cons_self ..), rfl⟩)
          have h2 := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
          linarith
      exact haux Λ₁ hΛ_Fnz
    have hle_B : (Λ₁.length : ℝ) * ε ≤ Btot := by linarith
    dsimp only [M0]
    rw [dite_eq_left hne]
    have hnat : Λ₁.length ≤ Nat.floor (Btot / ε) := Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_B)
    dsimp only [ε] at hnat
    omega
  have hWmin_le : Wmin ≤ gr (exY dd).1 := by
    have hneF : Fset.Nonempty := ⟨_, hdd_F⟩
    dsimp only [Wmin]
    rw [dite_eq_left hneF]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hdd_F, rfl⟩)
  have hdd_k_mul := hdd_lb_of_prod dd P₁ i₀ α o Wmin M0 hWmin_le (hlen.le.trans hlen_M0) hrep
  have hdd_k_ge : Kdd ≤ (exY dd).2 := by
    dsimp only [Kdd]
    by_cases he : Even r
    · rw [ite_eq_left he] at hdd_k_mul
      have hle0 : min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ))) ≤ 0 := min_le_left _ _
      have hleW : min 0 (Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ))) ≤
          Wmin - (2 * (Dmax : ℤ) + (M0 : ℤ) * (Dmax : ℤ)) := min_le_right _ _
      omega
    · rw [ite_eq_right he, mul_one] at hdd_k_mul
      exact le_trans (min_le_right _ _) hdd_k_mul
  have hφ_k_ge : -(Bmax : ℤ) ≤ φ.1.2 := by
    have hb : Nbound φ.1.1 (φ.2 + Finsupp.single a 1) ≤ Bmax :=
      Finset.le_sup (f := fun q => Nbound q.1 q.2) hφ_F
    omega
  have hΛ_k_ge : -((Λ₁.length : ℤ) * (Bmax : ℤ)) ≤ (Λ₁.map fun y => y.1.2).sum := by
    have haux : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
        (∀ y ∈ ys, (y.1.1, y.2) ∈ Fset ∧ -((Nbound y.1.1 y.2 : ℕ) : ℤ) ≤ y.1.2) →
        -((ys.length : ℤ) * (Bmax : ℤ)) ≤ (ys.map fun y => y.1.2).sum := by
      intro ys; induction ys with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hall
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        have h1 := hall y (List.mem_cons_self ..)
        have hb : Nbound y.1.1 y.2 ≤ Bmax := Finset.le_sup (f := fun q => Nbound q.1 q.2) h1.1
        have ih' := ih fun z hz => hall z (List.mem_cons_of_mem y hz)
        linarith
    exact haux Λ₁ fun y hy => ⟨(Finset.mem_filter.mp (hΛ_Fnz y hy)).1, (hΛA y hy).2.2⟩
  have hmul_le : (Λ₁.length : ℤ) * (Bmax : ℤ) ≤ (M0 : ℤ) * (Bmax : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_M0) (Int.natCast_nonneg Bmax)
  rw [← hsum2] at hk
  push_cast at hk
  linarith

end HodgeAtoms
