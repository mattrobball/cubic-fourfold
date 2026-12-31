module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.List.Permutation
public import TauCeti.Data.Multiset.Sort

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- The number of inversions in a word of basis indices, weighted by products of the
basis degrees; this is the exponent of the sign by which a graded-symmetric
evaluation changes when the word is rearranged into increasing order. -/
def basisInversionWeight {N : Type*} [LinearOrder N] (degree : N → ℕ) (w : List N) : ℕ :=
  (w.tails.map fun tail =>
    match tail with
    | [] => 0
    | i :: rest => (rest.map fun j => if j < i then degree i * degree j else 0).sum).sum

/-- The inversion weight of a cons list splits off the contribution of the head. -/
theorem basisInversionWeight_cons {N : Type*} [LinearOrder N] (degree : N → ℕ) (x : N)
    (rest : List N) :
    basisInversionWeight degree (x :: rest) =
      (rest.map fun j => if j < x then degree x * degree j else 0).sum +
        basisInversionWeight degree rest := by
  simp [basisInversionWeight]

/-- Rearranging a homogeneous basis word into increasing order multiplies a
graded-symmetric evaluation by the inversion sign. -/
theorem eval_basisWord_sorted_of_hsym {ι : Type*} [LinearOrder ι] :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : ι → H) (degree : ι → ℕ)
      (hdegree : ∀ i q, q ≠ degree i → (basis i) q = 0)
      (E : List H → Module.Dual (Polynomial ℂ) H)
      (hsym : ∀ (pre : List H) (x y : H) (post : List H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        E (pre ++ x :: y :: post) =
          ((-1 : Polynomial ℂ) ^ (p * q)) • E (pre ++ y :: x :: post))
      (pre : List H) (w : List ι),
      E (pre ++ w.map basis) =
        ((-1 : Polynomial ℂ) ^ basisInversionWeight degree w) •
          E (pre ++ (((w : Multiset ι).sort (· ≤ ·)).map basis)) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis degree hdegree E hsym pre w
  classical
  have hpd : ∀ i : ι, PureDegree (degree i) (basis i) := fun i =>
    pureDegree_of_ne (hdegree i)
  have hmove : ∀ (s : List ι), s.Pairwise (· ≤ ·) → ∀ (x : ι)
      (p : List H),
      E (p ++ basis x :: s.map basis) =
        ((-1 : Polynomial ℂ) ^
          (s.map fun j => if j < x then degree x * degree j else 0).sum) •
          E (p ++ (s.orderedInsert (· ≤ ·) x).map basis) := by
    intro s
    induction s with
    | nil =>
      intro _ x p
      simp
    | cons y t ih =>
      intro hs x p
      obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hs
      by_cases hxy : x ≤ y
      · have hins : (y :: t).orderedInsert (· ≤ ·) x = x :: y :: t := by
          simp [List.orderedInsert_cons, hxy]
        have hsum0 : ((y :: t).map fun j => if j < x then degree x * degree j else 0).sum =
            0 := by
          have htail : (t.map fun j => if j < x then degree x * degree j else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            rw [List.mem_map] at hv
            obtain ⟨j, hj, rfl⟩ := hv
            rw [ite_eq_right (not_lt.mpr ((hxy.trans (hy j hj))))]
          rw [List.map_cons, List.sum_cons, ite_eq_right (not_lt.mpr hxy), htail, add_zero]
        rw [hins]
        change E (p ++ basis x :: (y :: t).map basis) =
          ((-1 : Polynomial ℂ) ^ ((y :: t).map fun j => if j < x then degree x * degree j else 0).sum) •
            E (p ++ (x :: y :: t).map basis)
        rw [hsum0, pow_zero, one_smul]
        rfl
      · have hlt : y < x := not_le.mp hxy
        have hins : (y :: t).orderedInsert (· ≤ ·) x = y :: t.orderedInsert (· ≤ ·) x := by
          simp [List.orderedInsert_cons, hxy]
        have hswap : E (p ++ basis x :: basis y :: t.map basis) =
            ((-1 : Polynomial ℂ) ^ (degree x * degree y)) •
              E (p ++ basis y :: basis x :: t.map basis) :=
          hsym p (basis x) (basis y) (t.map basis) (degree x) (degree y)
            (hpd x) (hpd y)
        simp only [List.map_cons] at *
        rw [hswap]
        have hp : (p ++ [basis y]) ++ basis x :: t.map basis =
            p ++ basis y :: basis x :: t.map basis := by simp
        rw [← hp, ih ht x (p ++ [basis y])]
        rw [hins]
        rw [show (p ++ [basis y]) ++
              (t.orderedInsert (· ≤ ·) x).map basis =
            p ++ basis y :: (t.orderedInsert (· ≤ ·) x).map basis by simp]
        rw [smul_smul, ← pow_add]
        congr 1
        rw [List.sum_cons, ite_eq_left hlt]
  have hsort : ∀ (w : List ι) (p : List H),
      E (p ++ w.map basis) =
        ((-1 : Polynomial ℂ) ^ basisInversionWeight degree w) •
          E (p ++ (((w : Multiset ι).sort (· ≤ ·)).map basis)) := by
    intro w
    induction w with
    | nil =>
      intro p
      simp [basisInversionWeight]
    | cons x t ih =>
      intro p
      have hinv : basisInversionWeight degree (x :: t) =
          (t.map fun j => if j < x then degree x * degree j else 0).sum +
            basisInversionWeight degree t := basisInversionWeight_cons degree x t
      have hpre : p ++ (x :: t).map basis =
          (p ++ [basis x]) ++ t.map basis := by
        simp [List.map]
      rw [hpre, ih (p ++ [basis x])]
      rw [show (p ++ [basis x]) ++
            (((t : Multiset ι).sort (· ≤ ·)).map basis) =
          p ++ basis x ::
            (((t : Multiset ι).sort (· ≤ ·)).map basis) by simp]
      rw [hmove ((t : Multiset ι).sort (· ≤ ·))
        (Multiset.pairwise_sort (s := (↑t : Multiset ι)) (r := (· ≤ ·))) x p]
      have hperm : List.Perm (((t : Multiset ι).sort (· ≤ ·))) t := by
        rw [← Multiset.coe_eq_coe]
        exact Multiset.sort_eq _ _
      have hsum_eq : (((t : Multiset ι).sort (· ≤ ·)).map
            (fun j => if j < x then degree x * degree j else 0)).sum =
          (t.map fun j => if j < x then degree x * degree j else 0).sum :=
        hperm.map _ |>.sum_eq
      have hsortcons : ((↑(x :: t) : Multiset ι)).sort (· ≤ ·) =
          (((t : Multiset ι).sort (· ≤ ·)).orderedInsert (· ≤ ·) x) := by
        have hcoe : ((↑(x :: t) : Multiset ι)) =
            x ::ₘ (↑t : Multiset ι) := by simp
        rw [hcoe]
        exact Multiset.sort_cons_eq_orderedInsert (· ≤ ·) x _
      rw [hsortcons]
      rw [smul_smul, ← pow_add, hinv]
      congr 1
      rw [hsum_eq]
      ac_rfl
  exact hsort w pre

end HodgeAtoms
