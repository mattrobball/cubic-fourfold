module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_residue_bounds
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.completed_column_sum
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.completedLoop_mod
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_inverse_completed
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_column_shift
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_displacement
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.factorization
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.shift_model
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.coordinate_inverse
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- The triangular inverse restores every positive input from its projected solution. Applying the fundamental solution to the triangular inverse gives the full tangent loop. -/
theorem ruling_inverse_laws
    {I : Type} [Fintype I] [LinearOrder I] {R : Type} [Ring R] [Algebra ℂ R]
    [SupercommutativeRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [T2Space R] [Module ℚ R]
    {one : I} {deg : I → ℕ} {N : ℕ} {g : I → I → ℂ}
    {dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)} {C : List (ℕ ×ₗ I) → R}
    (data : TopologicalWordData one deg N g dual C)
    (hadm :
      let grading := SupercommutativeRing.grading (A := R)
      letI : GradedRing grading := SupercommutativeRing.graded (A := R)
      (∀ U ∈ nhds (0 : R), ∃ J : Ideal R, J.IsTwoSided ∧ J.IsHomogeneous grading ∧
        IsOpen (J : Set R) ∧ (J : Set R) ⊆ U) ∧
      (∀ w, IsComplete (grading w : Set R)) ∧
      (∀ c : ℂ, algebraMap ℂ R c ∈ grading (0, 0)) ∧
      (∀ w x, x ∈ grading (w, 1) → x * x = 0)) :
    (by
        classical
        let grading := SupercommutativeRing.grading (A := R)
        letI : GradedRing grading := SupercommutativeRing.graded (A := R)
        let Index := ℕ ×ₗ I
        let F : (Index →₀ ℕ) → R := fun m => descendantBulkCoefficient
          (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) m C
        let Series := (Index →₀ ℕ) → R
        let Loop := ℤ → I → R
        let signDegree (a : I) : ZMod 2 := deg a
        let valid (m : Index →₀ ℕ) : Prop :=
          ∀ j : Index, signDegree j.2 = 1 → m j ≤ 1
        let D (j : Index) (f : Series) : Series := fun m =>
          let next := m + Finsupp.single j 1
          if valid next then
            let exponent := (signDegree j.2).val *
              m.sum (fun l e => if l < j then (signDegree l.2).val * e else 0)
            (-1 : R) ^ exponent * (m j + 1 : ℕ) * f next
          else 0
        let term (f : Series) (t : Loop) (m : Index →₀ ℕ) : R :=
          f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
        let eval (f : Series) (t : Loop) : R := ∑' m, term f t m
        let z : Loop → Loop := fun v n a => v (n - 1) a
        let unit : Loop := fun n a => if n = 0 ∧ a = one then 1 else 0
        let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
          ∀ n a, v n a ∈ grading (w.1 - deg a - 2 * n, w.2 - signDegree a)
        let completed (v : Loop) : Prop :=
          (∀ U ∈ nhds (0 : R), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
          (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
            ⨆ w ∈ W, grading (w.1 - deg a - 2 * n, w.2 - signDegree a))
        let small : Loop → Prop := fun v => ∀ n a, IsTopologicallyNilpotent (v n a)
        let pos : Loop → Loop := fun v n a => if n < 0 then 0 else v n a
        let P : Set Loop := {v | completed v ∧ pos v = v}
        let displacements : Set Loop := {t ∈ P | ofWeight (2, 0) t ∧ small t}
        let primaries : Set Loop := {τ ∈ displacements | ∀ n ≠ 0, ∀ a, τ n a = 0}
        let units : Set Loop := {v ∈ P | ofWeight (0, 0) v ∧ small (v - unit)}
        let residue (f : Index → R) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap ℂ R (dual (Pi.single a 1) b) *
              (-1 : R) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        let hessTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second t l n a
        let tangent (t v : Loop) : Loop :=
          v + fun n a => ∑' l, hessTerm t v n a l
        let solutionTerm (τ v : Loop) (n : ℤ) (a : I) (l : Index) : R :=
          v l.1 l.2 * second τ (0, l.2) (n - l.1) a
        let M (τ v : Loop) : Loop :=
          v + fun n a => ∑' l, solutionTerm τ v n a l
        let invCol (t : Loop) (l : Index) (n : ℤ) (a : I) :=
          if 0 ≤ n ∧ n < (l.1 : ℤ) then
            -second t (toLex (l.1 - n.toNat - 1, l.2)) (-1) a else 0
        let invTerm (t v : Loop) (n : ℤ) (a : I) (l : Index) :=
          v l.1 l.2 * invCol t l n a
        let inv (t v : Loop) : Loop := v + fun n a => ∑' l, invTerm t v n a l
        exact (∀ t ∈ displacements, ∀ v ∈ P,
          inv t (pos (M t v)) = v ∧ M t (inv t v) = tangent t v)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second hessTerm tangent
    solutionTerm M invCol invTerm inv t ht v hv
  classical
  letI : GradedRing grading := SupercommutativeRing.graded (A := R)
  let col (k : ℕ) (a : I) (n : ℤ) (b : I) :=
    if 0 ≤ n then (if n = (k : ℤ) then (if b = a then (1 : R) else 0) else 0)
    else second t (toLex (k,a)) n b
  let c (k : ℕ) (a b : I) := second t (toLex (k,a)) (-1) b
  let T : (ℕ × I →₀ R) →ₗ[R] Loop :=
    Finsupp.linearCombination R (fun i => col i.1 i.2)
  have hT (k : ℕ) (a : I) : T (Finsupp.single (k,a) 1) = col k a := by
    simp only [T, Finsupp.linearCombination_single, one_smul]
  have hpos (x : ℕ × I) (n : ℕ) (b : I) :
      T (Finsupp.single x 1) n b = (Finsupp.single x (1 : R)) (n,b) := by
    obtain ⟨k,a⟩ := x
    rw [hT]
    simp [col, Finsupp.single_apply, Prod.mk.injEq, eq_comm, ite_and]
  obtain ⟨Z, zz, L, hZ, hz, hL, hshift, hzero⟩ := finiteLoop_shift_model T
  have hstar (k : ℕ) (a : I) :
      zz (T (Finsupp.single (k,a) 1)) = T (Finsupp.single (k+1,a) 1) +
        ∑ b, c k a b • T (Finsupp.single (0,b) 1) := by
    funext n b
    simp only [Loop, hz, hT, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ruling_column_shift data hadm t ht k a n b
  obtain ⟨φ, hb, hs, hfac, hbije, _, _⟩ :=
    finiteLoop_factorization T L Z zz c hpos hZ hzero hshift hstar
  have hφ := finiteLoop_coordinate_inverse Z φ c hZ hb hs
  have hp := (finiteLoop_positive_injective T hpos).1
  have hc := ruling_inverse_completed data hadm t ht
  have hn (w : Loop) (hw : w ∈ P) (n : ℤ) (b : I) (h : n < 0) : w n b = 0 := by
    have he := congrFun (congrFun hw.2 n) b
    simpa only [pos, ite_eq_left h] using he.symm
  have step (J : Ideal R) [J.IsTwoSided] (ho : IsOpen (J : Set R)) :
      let f := Ideal.Quotient.mk J
      (∀ n b, f (inv t (pos (M t v)) n b) = f (v n b)) ∧
      (∀ n b, f (M t (inv t v) n b) = f (tangent t v n b)) := by
    intro f
    let rep (w : Loop) (x : ℕ × I →₀ R) := ∀ i : ℕ × I, f (w i.1 i.2) = f (x i)
    have hfin : {i : ℕ × I | v i.1 i.2 ∉ J}.Finite := by
      have h := hv.1.1 (J : Set R) (ho.mem_nhds J.zero_mem)
      exact h.preimage (f := fun i : ℕ × I => ((i.1 : ℤ),i.2)) (Function.Injective.injOn (by
        rintro ⟨k,a⟩ ⟨l,b⟩ he
        simpa using he))
    let x : ℕ × I →₀ R := Finsupp.onFinset hfin.toFinset
      (fun i => if v i.1 i.2 ∈ J then 0 else v i.1 i.2)
      (by intro i hi; exact hfin.mem_toFinset.mpr (fun hj => hi (ite_eq_left hj)))
    have hx : rep v x := by
      intro i
      simp only [x, Finsupp.onFinset_apply]
      split
      · rename_i hi
        rw [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hi
      · rfl
    let base (n : ℤ) (b : I) : (ℕ × I →₀ R) →ₗ[R] R :=
      if 0 ≤ n then Finsupp.lapply (n.toNat,b) else 0
    have hbase (w : Loop) (hw : w ∈ P) (u : ℕ × I →₀ R) (hu : rep w u) (n : ℤ) (b : I) :
        f (w n b) = f (base n b u) := by
      unfold base
      split
      · rename_i h
        have hh := hu (n.toNat,b)
        simpa only [Finsupp.lapply_apply, Int.toNat_of_nonneg h] using hh
      · rename_i h
        rw [hn w hw n b (not_le.mp h)]
        rfl
    have hsingle (n : ℤ) (b : I) (k : ℕ) (a : I) :
        base n b (Finsupp.single (k,a) 1) = if n = ↑k ∧ b = a then 1 else 0 := by
      unfold base
      split
      · rename_i h
        rw [Finsupp.lapply_apply, Finsupp.single_apply]
        have hh : (k,a) = (n.toNat,b) ↔ n = ↑k ∧ b = a := by
          simp only [Prod.mk.injEq, eq_comm (a := a)]
          exact and_congr (by omega) Iff.rfl
        simp only [hh]
      · rename_i h
        rw [ite_eq_right (show ¬ (n = ↑k ∧ b = a) by omega)]
        rfl
    have hcol (k : ℕ) (a : I) (n : ℤ) (b : I) :
        col k a n b = base n b (Finsupp.single (k,a) 1) + second t (toLex (k,a)) n b := by
      by_cases h : 0 ≤ n
      · lift n to ℕ using h
        rw [show second t (toLex (k,a)) n b = 0 from ite_eq_right (by omega), add_zero]
        exact (congrFun (congrFun (hT k a).symm n) b).trans
          ((hpos (k,a) n b).trans (by simp [base]))
      · simp [col,base,h]
    have hM (w : Loop) (hw : w ∈ P) (u : ℕ × I →₀ R) (hu : rep w u) (n : ℤ) (b : I) :
        f (M t w n b) = f (L u n b) := by
      let A : (ℕ × I →₀ R) →ₗ[R] R := (LinearMap.proj b).comp ((LinearMap.proj n).comp L)
      have he (k : ℕ) (a : I) : (A - base n b) (Finsupp.single (k,a) 1) =
          second t (toLex (0,a)) (n - k) b := by
        change L _ n b - _ = _
        simp only [hL, hT, hcol, hsingle, show n - (k : ℤ) = ((0 : ℕ) : ℤ) ↔ n = ↑k by omega,
          add_sub_cancel_left]
      have hh := completedLoop_mod J ho (fun j => w j.1 j.2) u hu (A - base n b)
        (fun j => second t (toLex (0,j.2)) (n - j.1) b) he (((hc w hw).1.1 n b).hasSum)
      change f (w n b + ∑' j, solutionTerm t w n b j) = f (A u)
      rw [map_add, hbase w hw u hu]
      exact (congrArg (f (base n b u) + ·) hh).trans (by rw [LinearMap.sub_apply, map_sub]; abel)
    have hi (w : Loop) (hw : w ∈ P) (u : ℕ × I →₀ R) (hu : rep w u) : rep (inv t w) (φ u) := by
      rintro ⟨n,b⟩
      let A : (ℕ × I →₀ R) →ₗ[R] R := (Finsupp.lapply (n,b)).comp φ
      have he (k : ℕ) (a : I) : (A - base n b) (Finsupp.single (k,a) 1) =
          invCol t (toLex (k,a)) n b := by
        change φ _ (n,b) - _ = _
        rw [hφ]
        simp only [hsingle, Nat.cast_inj]
        simp only [invCol, c, Nat.cast_nonneg, true_and, Int.toNat_natCast, Nat.cast_lt]
        by_cases h : n = k ∧ b = a <;> simp only [h, ite_true, ite_false, add_sub_cancel_left] <;> rfl
      have hh := completedLoop_mod J ho (fun j => w j.1 j.2) u hu (A - base n b)
        (fun j => invCol t j n b) he (((hc w hw).2.1 n b).hasSum)
      change f (w n b + ∑' j, invTerm t w n b j) = f (A u)
      rw [map_add, hbase w hw u hu]
      exact (congrArg (f (base n b u) + ·) hh).trans (by rw [LinearMap.sub_apply, map_sub]; abel)
    constructor
    · intro n b
      obtain ⟨y,hy⟩ := hbije.surjective x
      have hr : rep (pos (M t v)) y := by
        rintro ⟨k,a⟩
        change f (pos (M t v) k a) = f (y (k,a))
        rw [show pos (M t v) k a = M t v k a from ite_eq_right (by omega),
          hM v hv x hx, ← hy, hfac, hp]
      have hu := hi _ (hc v hv).1.2 y hr
      rw [hy] at hu
      exact (hbase _ (hc _ (hc v hv).1.2).2.2 x hu n b).trans (hbase v hv x hx n b).symm
    · intro n b
      rw [hM _ (hc v hv).2.2 _ (hi v hv x hx), hfac]
      let A : (ℕ × I →₀ R) →ₗ[R] R := (LinearMap.proj b).comp ((LinearMap.proj n).comp T)
      have he (k : ℕ) (a : I) : (A - base n b) (Finsupp.single (k,a) 1) =
          second t (toLex (k,a)) n b := by
        change T _ n b - _ = _
        rw [hT, hcol, add_sub_cancel_left]
      have hsum := (ruling_displacement data hadm t ht).2.2.2.2.2 v hv
      have hh := completedLoop_mod J ho (fun j => v j.1 j.2) x hx (A - base n b)
        (fun j => second t j n b) he ((hsum.1 n b).hasSum)
      symm
      change f (v n b + ∑' j, hessTerm t v n b j) = f (A x)
      rw [map_add, hbase v hv x hx]
      exact (congrArg (f (base n b x) + ·) hh).trans (by rw [LinearMap.sub_apply, map_sub]; abel)
  constructor
  · funext n b
    exact eq_of_open_quotients (fun J => J.IsHomogeneous grading) hadm.1 _ _
      fun J _ _ ho => (step J ho).1 n b
  · funext n b
    exact eq_of_open_quotients (fun J => J.IsHomogeneous grading) hadm.1 _ _
      fun J _ _ ho => (step J ho).2 n b

end HodgeAtoms.FormalRuling
