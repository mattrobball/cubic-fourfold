module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.LineRestriction

@[expose] public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.line_counts.normal_unobstructed_pencil_exists"]
theorem normalUnobstructedPencilExists
    (q : Fin 4 → MvPolynomial (Fin 2) ℂ)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hbase : ∀ s t : ℂ, (s, t) ≠ (0, 0) →
      ∃ i, MvPolynomial.eval (fun k => if k = 0 then s else t) (q i) ≠ 0) :
    ∃ a b : Fin 4 → ℂ,
      ∀ s t : ℂ, (s, t) ≠ (0, 0) →
        MvPolynomial.eval (fun k => if k = 0 then s else t)
            (∑ k, MvPolynomial.C (a k) * q k) ≠ 0 ∨
          MvPolynomial.eval (fun k => if k = 0 then s else t)
            (∑ k, MvPolynomial.C (b k) * q k) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hbase 1 0 (by norm_num)
  let p : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, 1] (q i)
  have hpHom : p.homogenize 2 = q i := by
    exact Polynomial.homogenize_eq_of_isHomogeneous (hq i) rfl
  have hpNe : p ≠ 0 := by
    intro hp
    have hqi : q i = 0 := by
      rw [← hpHom, hp]
      simp
    exact hi (by simp [hqi])
  have hpEval (x : ℂ) :
      p.eval x = MvPolynomial.eval (fun k => if k = 0 then x else 1) (q i) := by
    let a₀ : Fin 2 → ℂ := fun k => if k = 0 then 0 else 1
    let v₀ : Fin 2 → ℂ := fun k => if k = 0 then 1 else 0
    have hmap : (fun k => Polynomial.C (a₀ k) + Polynomial.C (v₀ k) * Polynomial.X) =
        ![Polynomial.X, 1] := by
      ext k
      fin_cases k <;> simp [a₀, v₀]
    have hvec : a₀ + x • v₀ = (fun k => if k = 0 then x else 1) := by
      ext k
      fin_cases k <;> simp [a₀, v₀]
    change (MvPolynomial.aeval ![Polynomial.X, 1] (q i)).eval x = _
    rw [← hmap]
    simpa only [hvec] using
      (MvPolynomial.eval_aeval_C_add_C_mul_X (q i) a₀ v₀ x)
  let value : ℂ → Fin 4 → ℂ := fun x k =>
    MvPolynomial.eval (fun j => if j = 0 then x else 1) (q k)
  let rootPolynomial : ℂ → Polynomial ℂ := fun x =>
    ∑ k : Fin 4, Polynomial.C (value x k) * Polynomial.X ^ (k : ℕ)
  let roots : Finset ℂ := p.roots.toFinset
  have hRootPolynomialNe (x : ℂ) (hx : x ∈ roots) : rootPolynomial x ≠ 0 := by
    obtain ⟨j, hj⟩ := hbase x 1 (by simp)
    have hcoeff : (rootPolynomial x).coeff j.val = value x j := by
      calc
        (rootPolynomial x).coeff j.val =
            ∑ k : Fin 4, if j.val = k.val then value x k else 0 := by
          simp [rootPolynomial, value, Polynomial.coeff_C_mul_X_pow]
        _ = value x j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k hk hkj
            have hval : j.val ≠ k.val := by
              intro h
              apply hkj
              exact Fin.ext h.symm
            simp [hval]
          · simp
    have hcoeffNe : (rootPolynomial x).coeff j.val ≠ 0 := by
      rw [hcoeff]
      simpa [value] using hj
    intro hzero
    apply hcoeffNe
    simp [hzero]
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) (by
    intro m n h
    exact Nat.cast_inj.mp h)
  let forbidden : Finset ℂ :=
    roots.biUnion fun x => (rootPolynomial x).roots.toFinset
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset forbidden
  let a : Fin 4 → ℂ := fun k => if k = i then 1 else 0
  let b : Fin 4 → ℂ := fun k => c ^ (k : ℕ)
  let A : MvPolynomial (Fin 2) ℂ := ∑ k, MvPolynomial.C (a k) * q k
  let B : MvPolynomial (Fin 2) ℂ := ∑ k, MvPolynomial.C (b k) * q k
  have hA : A = q i := by
    simp [A, a]
  have hBHom : B.IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ (fun k => MvPolynomial.C (b k) * q k) 2
      (by
        intro k hk
        exact (hq k).C_mul (b k))
  have hBEval (x : ℂ) :
      MvPolynomial.eval (fun k => if k = 0 then x else 1) B =
        (rootPolynomial x).eval c := by
    calc
      MvPolynomial.eval (fun k => if k = 0 then x else 1) B =
          ∑ k : Fin 4, c ^ (k : ℕ) * value x k := by
        change MvPolynomial.eval (fun k => if k = 0 then x else 1)
          (∑ k : Fin 4, MvPolynomial.C (b k) * q k) = _
        rw [MvPolynomial.eval_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp [b, value]
      _ = ∑ k : Fin 4,
          (Polynomial.C (value x k) * Polynomial.X ^ (k : ℕ)).eval c := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Polynomial.eval_mul]
        simp only [Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact mul_comm _ _
      _ = (rootPolynomial x).eval c := by
        change (∑ k : Fin 4,
          (Polynomial.C (value x k) * Polynomial.X ^ (k : ℕ)).eval c) =
          (∑ k : Fin 4,
            Polynomial.C (value x k) * Polynomial.X ^ (k : ℕ)).eval c
        symm
        rw [Polynomial.eval_finsetSum]
  refine ⟨a, b, ?_⟩
  intro s t hst
  change MvPolynomial.eval (fun k => if k = 0 then s else t) A ≠ 0 ∨
    MvPolynomial.eval (fun k => if k = 0 then s else t) B ≠ 0
  by_cases ht : t = 0
  · have hs : s ≠ 0 := by
      intro hs
      apply hst
      simp [hs, ht]
    have hvec : (fun k : Fin 2 => if k = 0 then s else 0) =
        s • (fun k : Fin 2 => if k = 0 then (1 : ℂ) else 0) := by
      ext k
      fin_cases k <;> simp
    have hscale :
        MvPolynomial.eval (fun k => if k = 0 then s else 0) (q i) =
          s ^ 2 * MvPolynomial.eval (fun k => if k = 0 then 1 else 0) (q i) := by
      rw [hvec, (hq i).eval_smul]
    left
    rw [ht, hA, hscale]
    exact mul_ne_zero (pow_ne_zero 2 hs) hi
  · let x : ℂ := s / t
    have hvec : (fun k : Fin 2 => if k = 0 then s else t) =
        t • (fun k : Fin 2 => if k = 0 then x else 1) := by
      ext k
      fin_cases k
      · change s = t * (s / t)
        calc
          s = (s / t) * t := (div_mul_cancel₀ s ht).symm
          _ = t * (s / t) := mul_comm _ _
      · simp
    have hAscale :
        MvPolynomial.eval (fun k => if k = 0 then s else t) (q i) =
          t ^ 2 * MvPolynomial.eval (fun k => if k = 0 then x else 1) (q i) := by
      rw [hvec, (hq i).eval_smul]
    have hBscale :
        MvPolynomial.eval (fun k => if k = 0 then s else t) B =
          t ^ 2 * MvPolynomial.eval (fun k => if k = 0 then x else 1) B := by
      rw [hvec, hBHom.eval_smul]
    by_cases hAz : MvPolynomial.eval (fun k => if k = 0 then s else t) A = 0
    · have hAx : MvPolynomial.eval (fun k => if k = 0 then x else 1) (q i) = 0 := by
        rw [hA, hAscale] at hAz
        exact (mul_eq_zero.mp hAz).resolve_left (pow_ne_zero 2 ht)
      have hxRoot : x ∈ roots := by
        have hmem : x ∈ p.roots := by
          rw [Polynomial.mem_roots hpNe]
          change p.eval x = 0
          rw [hpEval]
          exact hAx
        simpa [roots] using hmem
      have hcRoot : c ∉ (rootPolynomial x).roots.toFinset := by
        intro hcx
        exact hc (Finset.mem_biUnion.mpr ⟨x, hxRoot, hcx⟩)
      have hRne : (rootPolynomial x).eval c ≠ 0 := by
        intro hzero
        apply hcRoot
        apply Multiset.mem_toFinset.mpr
        exact (Polynomial.mem_roots (hRootPolynomialNe x hxRoot)).2 hzero
      have hBx : MvPolynomial.eval (fun k => if k = 0 then x else 1) B ≠ 0 := by
        rw [hBEval]
        exact hRne
      right
      rw [hBscale]
      exact mul_ne_zero (pow_ne_zero 2 ht) hBx
    · exact Or.inl (by simpa [hA] using hAz)

end HodgeAtoms
