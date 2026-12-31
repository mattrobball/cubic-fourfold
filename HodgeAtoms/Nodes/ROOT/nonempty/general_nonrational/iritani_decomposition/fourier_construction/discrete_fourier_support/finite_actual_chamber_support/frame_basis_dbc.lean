module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_sort
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.sign

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]


/-- The parity label of a homogeneous basis class: true in odd cohomological degree. -/
def basisOdd {N : ℕ} (degree : Fin N → ℕ) : Fin N → Bool :=
  fun i => decide (degree i % 2 = 1)

/-- The sign by which swapping two homogeneous basis classes acts on an evaluation:
its lift through the rational-to-polynomial scalar map equals the Koszul sign. -/
theorem neg_one_pow_mul_eq_basisOdd {N : ℕ} (degree : Fin N → ℕ) (i j : Fin N) :
    ((-1 : Polynomial ℂ) ^ (degree i * degree j)) =
      algebraMap ℚ (Polynomial ℂ)
        ((-1 : ℚ) ^ (if basisOdd degree i = true ∧ basisOdd degree j = true then 1 else 0)) := by
  have hmodNat : (degree i * degree j) % 2 =
      (if basisOdd degree i = true ∧ basisOdd degree j = true then 1 else 0) := by
    rcases Nat.mod_two_eq_zero_or_one (degree i) with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one (degree j) with hj | hj <;>
    simp [basisOdd, hi, hj, Nat.mul_mod]
  have hmod : degree i * degree j ≡
      (if basisOdd degree i = true ∧ basisOdd degree j = true then 1 else 0) [MOD 2] := by
    rw [Nat.ModEq, hmodNat]
    split_ifs <;> norm_num
  calc ((-1 : Polynomial ℂ) ^ (degree i * degree j))
      = (-1 : Polynomial ℂ) ^
          (if basisOdd degree i = true ∧ basisOdd degree j = true then 1 else 0) :=
        negOnePow_eq_of_modEq hmod
    _ = algebraMap ℚ (Polynomial ℂ)
          ((-1 : ℚ) ^ (if basisOdd degree i = true ∧ basisOdd degree j = true then 1 else 0)) := by
        rw [map_pow, map_neg, map_one]

/-- A graded-symmetric evaluation on basis words vanishes when the word contains two
copies of a basis class of odd degree. -/
theorem eval_basisWord_eq_zero_of_repeated_odd {N : ℕ} :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → H) (degree : Fin N → ℕ)
      (hdegree : ∀ i q, q ≠ degree i → (basis i) q = 0)
      (E : List H → Module.Dual (Polynomial ℂ) H)
      (hsym : ∀ (pre : List H) (x y : H) (post : List H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        E (pre ++ x :: y :: post) =
          ((-1 : Polynomial ℂ) ^ (p * q)) • E (pre ++ y :: x :: post))
      (pre : List H) (i : Fin N) (y : List (Fin N)),
      Odd (degree i) →
      2 ≤ y.countP (fun j => decide (j = i)) →
      E (pre ++ y.map basis) = 0 := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis degree hdegree E hsym pre i y hodd hcount
  classical
  have hpd : ∀ i : Fin N, PureDegree (degree i) (basis i) := fun i =>
    pureDegree_of_ne (hdegree i)
  let p : Fin N → Bool := fun j => decide (j = i)
  have hzero_adj : ∀ (l1 l2 : List (Fin N)),
      E (pre ++ (l1 ++ i :: i :: l2).map basis) = 0 := by
    intro l1 l2
    have hlist : pre ++ (l1 ++ i :: i :: l2).map basis =
        (pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis := by simp
    rw [hlist]
    have heq : E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) =
        ((-1 : Polynomial ℂ) ^ (degree i * degree i)) •
          E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) :=
      hsym (pre ++ l1.map basis) (basis i) (basis i) (l2.map basis)
        (degree i) (degree i) (hpd i) (hpd i)
    have hneg : ((-1 : Polynomial ℂ) ^ (degree i * degree i)) = -1 :=
      Odd.neg_one_pow (hodd.mul hodd)
    have hx : E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) =
        -E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) :=
      heq.trans (by rw [hneg]; exact neg_one_smul (Polynomial ℂ) (E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis)))
    have h2 : (2 : Polynomial ℂ) •
        E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) = 0 := by
      calc (2 : Polynomial ℂ) • E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis)
          = E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) +
              E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) :=
            two_smul (Polynomial ℂ) _
        _ = E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) +
              -E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) :=
            congrArg (fun z => E ((pre ++ l1.map basis) ++ basis i :: basis i :: l2.map basis) + z) hx
        _ = 0 := add_neg_cancel _
    have hhalf : (Polynomial.C (1/2 : ℂ) : Polynomial ℂ) * (2 : Polynomial ℂ) = 1 := by
      rw [show (2 : Polynomial ℂ) = Polynomial.C (2 : ℂ) from
        (Polynomial.C_ofNat (R := ℂ) 2).symm, ← Polynomial.C_mul]
      norm_num
    have h2' := congrArg (fun z => (Polynomial.C (1/2 : ℂ) : Polynomial ℂ) • z) h2
    simp only [smul_zero, smul_smul, hhalf, one_smul] at h2'
    exact h2'
  have hadj : ∀ (s : List (Fin N)), s.Pairwise (· ≤ ·) → 2 ≤ s.countP p →
      ∃ l1 l2, s = l1 ++ i :: i :: l2 := by
    intro s
    induction s with
    | nil => intro _ hc; simp at hc
    | cons x xs ih =>
      intro hs hc
      obtain ⟨hxle, hxs⟩ := List.pairwise_cons.mp hs
      rw [List.countP_cons] at hc
      by_cases hxs2 : 2 ≤ xs.countP p
      · obtain ⟨l1, l2, h⟩ := ih hxs hxs2
        exact ⟨x :: l1, l2, by simp [h]⟩
      · have hxscnt : xs.countP p ≤ 1 := by omega
        have hpx : p x = true := by
          by_contra hpx
          have h0 : (if p x = true then 1 else 0) = 0 := by simp [hpx]
          omega
        have hxci : x = i := by simpa [p] using hpx
        have hxs1 : 1 ≤ xs.countP p := by
          rw [if_pos hpx] at hc
          omega
        cases xs with
        | nil => simp at hxs1
        | cons y ys =>
          obtain ⟨hyle, hys⟩ := List.pairwise_cons.mp hxs
          have hmem : ∃ z ∈ y :: ys, p z = true := by
            rw [← List.countP_pos_iff]
            omega
          obtain ⟨z, hz, hzp⟩ := hmem
          have hzi : z = i := by simpa [p] using hzp
          have hyi : y = i := by
            rcases List.mem_cons.mp hz with rfl | hzys
            · exact hzi
            · have hxy : i ≤ y := by rw [← hxci]; exact hxle y (by simp)
              have hyz : y ≤ i := by rw [← hzi]; exact hyle z hzys
              exact le_antisymm hyz hxy
          exact ⟨[], ys, by simp [hxci, hyi]⟩
  have hperm : List.Perm (((y : Multiset (Fin N)).sort (· ≤ ·))) y := by
    rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq _ _
  have hcnts : 2 ≤ (((y : Multiset (Fin N)).sort (· ≤ ·))).countP p := by
    rw [hperm.countP_eq p]
    exact hcount
  obtain ⟨l1, l2, hsl⟩ := hadj (((y : Multiset (Fin N)).sort (· ≤ ·)))
    (Multiset.pairwise_sort (s := (y : Multiset (Fin N))) (r := (· ≤ ·))) hcnts
  rw [eval_basisWord_sorted_of_hsym (Z := Z) basis degree hdegree E hsym pre y]
  have hE0 : E (pre ++ (((y : Multiset (Fin N)).sort (· ≤ ·)).map basis)) = 0 := by
    rw [hsl]
    exact hzero_adj l1 l2
  rw [hE0, smul_zero]

/-- The scalar converting the sorted basis-word evaluation at a basis multiset into the
normalized bulk coefficient. It is zero when the multiset repeats an odd basis class. -/
def basisWordScalar {N : ℕ} (degree : Fin N → ℕ) (y : List (Fin N)) : Polynomial ℂ :=
  let M : Multiset (Fin N) := y
  let m : Fin N →₀ ℕ := M.toFinsupp
  if ∃ i ∈ m.support, basisOdd degree i = true ∧ 1 < m i then 0
  else
    algebraMap ℚ (Polynomial ℂ)
      ((m.prod fun _ n => (n.factorial : ℚ)) *
        ((-1 : ℚ) ^ (M.countP (fun i => basisOdd degree i = true) *
          (M.countP (fun i => basisOdd degree i = true) - 1) / 2)))
      * ((-1 : Polynomial ℂ) ^ basisInversionWeight degree y)

/-- A basis-word evaluation is a scalar multiple of the normalized bulk coefficient of
its multiset, with scalar independent of the evaluation. -/
theorem eval_basisWord_eq_smul_DBC {N : ℕ} :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → H) (degree : Fin N → ℕ)
      (hdegree : ∀ i q, q ≠ degree i → (basis i) q = 0)
      (E : List H → Module.Dual (Polynomial ℂ) H)
      (hsym : ∀ (pre : List H) (x y : H) (post : List H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        E (pre ++ x :: y :: post) =
          ((-1 : Polynomial ℂ) ^ (p * q)) • E (pre ++ y :: x :: post))
      (pre : List H) (y : List (Fin N)),
      E (pre ++ y.map basis) =
        basisWordScalar degree y •
          descendantBulkCoefficient (basisOdd degree)
            ((y : Multiset (Fin N)).toFinsupp)
            (fun z => E (pre ++ z.map basis)) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis degree hdegree E hsym pre y
  classical
  let M : Multiset (Fin N) := y
  let m : Fin N →₀ ℕ := M.toFinsupp
  let C : List (Fin N) → Module.Dual (Polynomial ℂ) H := fun z => E (pre ++ z.map basis)
  have hpd : ∀ i : Fin N, PureDegree (degree i) (basis i) := fun i =>
    pureDegree_of_ne (hdegree i)
  have hsymC : ∀ (l1 : List (Fin N)) (x y2 : Fin N) (l2 : List (Fin N)),
      C (l1 ++ x :: y2 :: l2) =
        ((-1 : ℚ) ^ (if basisOdd degree x = true ∧ basisOdd degree y2 = true then 1 else 0)) •
          C (l1 ++ y2 :: x :: l2) := by
    intro l1 x y2 l2
    have hlist1 : pre ++ (l1 ++ x :: y2 :: l2).map basis =
        (pre ++ l1.map basis) ++ basis x :: basis y2 :: l2.map basis := by simp
    have hlist2 : pre ++ (l1 ++ y2 :: x :: l2).map basis =
        (pre ++ l1.map basis) ++ basis y2 :: basis x :: l2.map basis := by simp
    have h := hsym (pre ++ l1.map basis) (basis x) (basis y2) (l2.map basis)
      (degree x) (degree y2) (hpd x) (hpd y2)
    change E (pre ++ (l1 ++ x :: y2 :: l2).map basis) =
      ((-1 : ℚ) ^ (if basisOdd degree x = true ∧ basisOdd degree y2 = true then 1 else 0)) •
        E (pre ++ (l1 ++ y2 :: x :: l2).map basis)
    rw [hlist1, hlist2, h, neg_one_pow_mul_eq_basisOdd degree x y2]
    exact IsScalarTower.algebraMap_smul (Polynomial ℂ)
      ((-1 : ℚ) ^ (if basisOdd degree x = true ∧ basisOdd degree y2 = true then 1 else 0))
      (E ((pre ++ l1.map basis) ++ basis y2 :: basis x :: l2.map basis))
  have hcountP_count : ∀ (l : List (Fin N)) (i : Fin N),
      Multiset.count i (l : Multiset (Fin N)) = l.countP (fun j => decide (j = i)) := by
    intro l i
    induction l with
    | nil => simp
    | cons z t ih =>
      rw [show ((z :: t : List (Fin N)) : Multiset (Fin N)) =
          z ::ₘ (t : Multiset (Fin N)) by simp, Multiset.count_cons,
        List.countP_cons, ih]
      by_cases hzi : z = i
      · simp [hzi]
      · have hzi' : i ≠ z := fun h => hzi h.symm
        simp [hzi, hzi']
  have hcount : ∀ i : Fin N, m i = y.countP (fun j => decide (j = i)) := by
    intro i
    rw [show m i = Multiset.count i (y : Multiset (Fin N)) by
      simp [m, M, Multiset.toFinsupp_apply]]
    exact hcountP_count y i
  by_cases hrep : ∃ i ∈ m.support, basisOdd degree i = true ∧ 1 < m i
  · have hscalar : basisWordScalar degree y = 0 := by
      dsimp only [basisWordScalar]
      rw [if_pos hrep]
    rw [hscalar, zero_smul]
    obtain ⟨i, hi, hib, hgt⟩ := hrep
    have hodd : Odd (degree i) := by
      have := hib
      simp [basisOdd] at this
      exact Nat.odd_iff.mpr this
    have hcnt : 2 ≤ y.countP (fun j => decide (j = i)) := by
      rw [← hcount i]
      omega
    exact eval_basisWord_eq_zero_of_repeated_odd (Z := Z) basis degree hdegree E hsym
      pre i y hodd hcnt
  · have hno : ∀ i ∈ m.support, basisOdd degree i = true → m i ≤ 1 := by
      intro i hi hib
      by_contra hle
      apply hrep
      exact ⟨i, hi, hib, by omega⟩
    have hDBC := descendantBulkCoefficient_eq_sorted (basisOdd degree) C hsymC m hno
    let invfact : ℚ := (m.prod fun _ n => (n.factorial : ℚ))⁻¹
    let oc : ℕ := M.countP (fun i => basisOdd degree i = true)
    let signQ : ℚ := (-1 : ℚ) ^ (oc * (oc - 1) / 2)
    have hmM : Finsupp.toMultiset m = M := by
      simpa [m] using Multiset.toFinsupp_toMultiset (s := M)
    have hDBC' : descendantBulkCoefficient (basisOdd degree) m C =
        algebraMap ℚ (Polynomial ℂ) (invfact * signQ) •
          C (M.sort (· ≤ ·)) := by
      have h' := hDBC
      rw [show Finsupp.toMultiset m = M from hmM] at h'
      change descendantBulkCoefficient (basisOdd degree) m C =
        invfact • (signQ • C (M.sort (· ≤ ·))) at h'
      rw [h', ← IsScalarTower.algebraMap_smul (Polynomial ℂ) invfact _,
        ← IsScalarTower.algebraMap_smul (Polynomial ℂ) signQ _,
        smul_smul, ← map_mul]
    have hprodne : (m.prod fun _ n => (n.factorial : ℚ)) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr (fun a _ => by
        exact_mod_cast Nat.factorial_ne_zero (m a))
    have hsignsq : signQ * signQ = 1 := by
      have hbase : ((-1 : ℚ) ^ (oc * (oc - 1) / 2)) *
          ((-1 : ℚ) ^ (oc * (oc - 1) / 2)) = 1 := by
        rcases Nat.even_or_odd (oc * (oc - 1) / 2) with he | ho
        · rw [he.neg_one_pow]; norm_num
        · rw [ho.neg_one_pow]; norm_num
      exact hbase
    have hcoef : algebraMap ℚ (Polynomial ℂ)
          ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) *
        algebraMap ℚ (Polynomial ℂ) (invfact * signQ) = 1 := by
      rw [← map_mul]
      have hinside : ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) *
          ((m.prod fun _ n => (n.factorial : ℚ))⁻¹ * signQ) = 1 := by
        calc ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) *
              ((m.prod fun _ n => (n.factorial : ℚ))⁻¹ * signQ)
            = ((m.prod fun _ n => (n.factorial : ℚ)) *
                (m.prod fun _ n => (n.factorial : ℚ))⁻¹) * (signQ * signQ) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hprodne, hsignsq]
          _ = 1 := one_mul 1
      rw [show (m.prod fun _ n => (n.factorial : ℚ)) * signQ * (invfact * signQ) = 1 from hinside,
        map_one]
    have hCexpr : C (M.sort (· ≤ ·)) =
        algebraMap ℚ (Polynomial ℂ)
          ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) •
          descendantBulkCoefficient (basisOdd degree) m C := by
      have htemp : algebraMap ℚ (Polynomial ℂ)
            ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) •
            descendantBulkCoefficient (basisOdd degree) m C =
          C (M.sort (· ≤ ·)) := by
        calc algebraMap ℚ (Polynomial ℂ)
              ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) •
              descendantBulkCoefficient (basisOdd degree) m C
            = algebraMap ℚ (Polynomial ℂ)
                ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) •
                (algebraMap ℚ (Polynomial ℂ) (invfact * signQ) •
                  C (M.sort (· ≤ ·))) := by rw [hDBC']
          _ = (algebraMap ℚ (Polynomial ℂ)
                ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) *
              algebraMap ℚ (Polynomial ℂ) (invfact * signQ)) •
                C (M.sort (· ≤ ·)) := by rw [smul_smul]
          _ = C (M.sort (· ≤ ·)) := by rw [hcoef, one_smul]
      exact htemp.symm
    have hscalar_eq : basisWordScalar degree y =
        algebraMap ℚ (Polynomial ℂ)
          ((m.prod fun _ n => (n.factorial : ℚ)) * signQ) *
          ((-1 : Polynomial ℂ) ^ basisInversionWeight degree y) := by
      dsimp only [basisWordScalar]
      rw [if_neg hrep]
    have hsortedC : E (pre ++ (((y : Multiset (Fin N)).sort (· ≤ ·)).map basis)) =
        C (M.sort (· ≤ ·)) := by
      change E (pre ++ (((y : Multiset (Fin N)).sort (· ≤ ·)).map basis)) =
        E (pre ++ ((M.sort (· ≤ ·)).map basis))
      rfl
    rw [hscalar_eq, eval_basisWord_sorted_of_hsym (Z := Z) basis degree hdegree E hsym pre y,
      hsortedC, hCexpr, smul_smul, mul_comm]

end HodgeAtoms
