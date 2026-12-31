module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.coeffs
public import Mathlib.Data.Finsupp.Weight

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- A finitely supported exponent vector of total degree `d` supports a monomial that is a
product of `d` variables. -/
@[blueprint "HodgeAtoms.monomial_eq_prod_X_of_degree"]
theorem monomial_eq_prod_X_of_degree (d : ℕ) (m : Fin 6 →₀ ℕ)
    (hm : Finsupp.degree m = d) :
    ∃ l : Fin d → Fin 6,
      (MvPolynomial.monomial m (1 : ℂ) : MvPolynomial (Fin 6) ℂ) =
        ∏ r : Fin d, MvPolynomial.X (l r) := by
  induction d generalizing m with
  | zero =>
      have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
      subst m
      refine ⟨Fin.elim0, ?_⟩
      simp
  | succ d ih =>
      have hmne : m ≠ 0 := by
        intro h
        rw [h] at hm
        simp at hm
      have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hmne
      obtain ⟨i, hi⟩ := hsupp
      have hmi : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      let m' := m - Finsupp.single i 1
      have hsplit : m' + Finsupp.single i 1 = m := by
        ext j
        by_cases hji : j = i
        · subst j
          have h1 : m i - 1 + 1 = m i := Nat.sub_add_cancel hmi
          simpa [m'] using h1
        · simp [m', hji]
      have hdegm' : Finsupp.degree m' = d := by
        have hdeg := congrArg Finsupp.degree hsplit
        rw [map_add, Finsupp.degree_single, hm] at hdeg
        omega
      obtain ⟨l', hl'⟩ := ih m' hdegm'
      refine ⟨Fin.cons i l', ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hl']
      have hm_eq : m = m' + Finsupp.single i 1 := hsplit.symm
      rw [hm_eq, MvPolynomial.monomial_add_single, pow_one]
      rw [mul_comm]

/-- The product of `n` linear polynomials has degree at most `n`. -/
@[blueprint "HodgeAtoms.linearProd_natDegree_le"]
theorem linearProd_natDegree_le (a b : ℕ) (x0 : ParamIdx a b → ℂ) (n : ℕ)
    (l : Fin n → Fin 6) (B : Type) [CommRing B] [Algebra ℂ B]
    (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) :
    (∏ r : Fin n,
      (Polynomial.C (∑ p : Fin (a + 1),
          algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
        Polynomial.C (∑ q : Fin (b + 1),
          algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)).natDegree ≤ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      have h1 : (Polynomial.C (∑ p : Fin (a + 1),
            algebraMap ℂ B (x0 (Sum.inl (p, l 0))) * u p) +
          Polynomial.C (∑ q : Fin (b + 1),
            algebraMap ℂ B (x0 (Sum.inr (q, l 0))) * v q) * Polynomial.X :
          Polynomial B).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
        simp [hk0, hk1]
      have h2 : (∏ r : Fin n,
          (Polynomial.C (∑ p : Fin (a + 1),
              algebraMap ℂ B (x0 (Sum.inl (p, Fin.tail l r))) * u p) +
            Polynomial.C (∑ q : Fin (b + 1),
              algebraMap ℂ B (x0 (Sum.inr (q, Fin.tail l r))) * v q) * Polynomial.X :
              Polynomial B)).natDegree ≤ n :=
        ih (Fin.tail l)
      exact (Polynomial.natDegree_mul_le_of_le h1 h2).trans (by omega)

/-- Decomposing a sum over `Fin (n+1)`-tuples into the head and the tail. -/
@[blueprint "HodgeAtoms.sum_fin_succ_fun"]
theorem sum_fin_succ_fun {α M : Type*} [AddCommMonoid M] {n : ℕ}
    [Fintype α] [DecidableEq α] (F : (Fin (n + 1) → α) → M) :
    ∑ β : Fin (n + 1) → α, F β =
      ∑ a : α, ∑ β' : Fin n → α, F (Fin.cons a β') := by
  symm
  rw [← Fintype.sum_prod_type' (f := fun (a : α) (β' : Fin n → α) => F (Fin.cons a β'))]
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
    (fun x : α × (Fin n → α) => F (Fin.cons x.1 x.2)) F ?_
  intro x
  simp [Fin.consEquiv_apply]

/-- Expanding the `u`-side contribution to the first factor of a product of linear forms. -/
@[blueprint "HodgeAtoms.mul_sum_u_expand"]
theorem mul_sum_u_expand (a b : ℕ) (x0 : ParamIdx a b → ℂ) (i' j : ℕ) (l0 : Fin 6)
    (c' : (Fin i' → Fin (a + 1)) → (Fin j → Fin (b + 1)) → ℂ)
    (B : Type) [CommRing B] [Algebra ℂ B]
    (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) (S : B)
    (hS : S = ∑ α' : Fin i' → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
      algebraMap ℂ B (c' α' β) *
        ((∏ r : Fin i', u (α' r)) * ∏ r : Fin j, v (β r))) :
    (∑ p : Fin (a + 1),
        algebraMap ℂ B (x0 (Sum.inl (p, l0))) * u p) * S =
      ∑ α : Fin (i' + 1) → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
        algebraMap ℂ B (x0 (Sum.inl (α 0, l0)) * c' (Fin.tail α) β) *
          ((∏ r : Fin (i' + 1), u (α r)) * ∏ r : Fin j, v (β r)) := by
  rw [hS, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_fin_succ_fun
    (fun α : Fin (i' + 1) → Fin (a + 1) => ∑ β : Fin j → Fin (b + 1),
      algebraMap ℂ B (x0 (Sum.inl (α 0, l0)) * c' (Fin.tail α) β) *
        ((∏ r : Fin (i' + 1), u (α r)) * ∏ r : Fin j, v (β r)))]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro α' _
  apply Finset.sum_congr rfl
  intro β _
  have htail : Fin.tail (Fin.cons p α' : Fin (i' + 1) → Fin (a + 1)) = α' := by
    funext r
    rfl
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
  rw [htail, map_mul]
  ring

/-- Expanding the `v`-side contribution to the first factor of a product of linear forms. -/
@[blueprint "HodgeAtoms.mul_sum_v_expand"]
theorem mul_sum_v_expand (a b : ℕ) (x0 : ParamIdx a b → ℂ) (i j' : ℕ) (l0 : Fin 6)
    (c' : (Fin i → Fin (a + 1)) → (Fin j' → Fin (b + 1)) → ℂ)
    (B : Type) [CommRing B] [Algebra ℂ B]
    (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) (S : B)
    (hS : S = ∑ α : Fin i → Fin (a + 1), ∑ β' : Fin j' → Fin (b + 1),
      algebraMap ℂ B (c' α β') *
        ((∏ r : Fin i, u (α r)) * ∏ r : Fin j', v (β' r))) :
    (∑ q : Fin (b + 1),
        algebraMap ℂ B (x0 (Sum.inr (q, l0))) * v q) * S =
      ∑ α : Fin i → Fin (a + 1), ∑ β : Fin (j' + 1) → Fin (b + 1),
        algebraMap ℂ B (x0 (Sum.inr (β 0, l0)) * c' α (Fin.tail β)) *
          ((∏ r : Fin i, u (α r)) * ∏ r : Fin (j' + 1), v (β r)) := by
  rw [hS, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  simp only [sum_fin_succ_fun]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro β' _
  have htail : Fin.tail (Fin.cons q β' : Fin (j' + 1) → Fin (b + 1)) = β' := by
    funext r
    rfl
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
  rw [htail, map_mul]
  ring

/-- The coefficient of `t^j` in a product of `n` linear forms expands as a polynomial in the
coordinates `u` and `v`, with coefficients independent of the coefficient ring `B`. -/
@[blueprint "HodgeAtoms.prod_linear_coeff_expansion"]
theorem prod_linear_coeff_expansion (a b : ℕ) (x0 : ParamIdx a b → ℂ) :
    ∀ (n i j : ℕ) (_ : i + j = n) (l : Fin n → Fin 6),
      ∃ c : (Fin i → Fin (a + 1)) → (Fin j → Fin (b + 1)) → ℂ,
        ∀ (B : Type) [CommRing B] [Algebra ℂ B]
          (u : Fin (a + 1) → B) (v : Fin (b + 1) → B),
          (∏ r : Fin n,
            (Polynomial.C (∑ p : Fin (a + 1),
                algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
              Polynomial.C (∑ q : Fin (b + 1),
                algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)).coeff j =
            ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
              algebraMap ℂ B (c α β) *
                ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
  intro n
  induction n with
  | zero =>
      intro i j hij l
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i
      subst j
      refine ⟨fun _ _ => 1, ?_⟩
      intro B _ _ u v
      simp
  | succ n ih =>
      intro i j hij l
      by_cases hi : i = 0
      · subst i
        have hj : j = n + 1 := by omega
        subst j
        obtain ⟨c', hc'⟩ := ih 0 n (by omega) (Fin.tail l)
        refine ⟨fun α β => x0 (Sum.inr (β 0, l 0)) * c' α (Fin.tail β), ?_⟩
        intro B _ _ u v
        let l0 := l 0
        let l' : Fin n → Fin 6 := Fin.tail l
        let A0 : B := ∑ p : Fin (a + 1),
          algebraMap ℂ B (x0 (Sum.inl (p, l0))) * u p
        let N0 : B := ∑ q : Fin (b + 1),
          algebraMap ℂ B (x0 (Sum.inr (q, l0))) * v q
        let G : Polynomial B := ∏ r : Fin n,
          (Polynomial.C (∑ p : Fin (a + 1),
              algebraMap ℂ B (x0 (Sum.inl (p, l' r))) * u p) +
            Polynomial.C (∑ q : Fin (b + 1),
              algebraMap ℂ B (x0 (Sum.inr (q, l' r))) * v q) * Polynomial.X)
        have hG : G.coeff n =
            ∑ α : Fin 0 → Fin (a + 1), ∑ β' : Fin n → Fin (b + 1),
              algebraMap ℂ B (c' α β') *
                ((∏ r : Fin 0, u (α r)) * ∏ r : Fin n, v (β' r)) := by
          dsimp only [G, l']
          exact hc' B u v
        have hGdeg : G.natDegree ≤ n := by
          dsimp only [G, l']
          exact linearProd_natDegree_le a b x0 n (Fin.tail l) B u v
        have hprod : (∏ r : Fin (n + 1),
            (Polynomial.C (∑ p : Fin (a + 1),
                algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
              Polynomial.C (∑ q : Fin (b + 1),
                algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)) =
            (Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G := by
          rw [Fin.prod_univ_succ]
          rfl
        have hcoeff_mul :
            ((Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G).coeff (n + 1) =
              A0 * G.coeff (n + 1) + N0 * G.coeff n := by
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          have hsecond : Polynomial.C N0 * Polynomial.X * G =
              (Polynomial.C N0 * G) * Polynomial.X := by
            rw [mul_assoc, mul_comm Polynomial.X G, ← mul_assoc]
          rw [hsecond, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
        have hzero : G.coeff (n + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        change (∏ r : Fin (n + 1),
            (Polynomial.C (∑ p : Fin (a + 1),
                algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
              Polynomial.C (∑ q : Fin (b + 1),
                algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)).coeff (n + 1) =
          ∑ α : Fin 0 → Fin (a + 1), ∑ β : Fin (n + 1) → Fin (b + 1),
            algebraMap ℂ B (x0 (Sum.inr (β 0, l 0)) * c' α (Fin.tail β)) *
              ((∏ r : Fin 0, u (α r)) * ∏ r : Fin (n + 1), v (β r))
        rw [hprod, hcoeff_mul, hzero, mul_zero, zero_add]
        exact mul_sum_v_expand a b x0 0 n l0 c' B u v (G.coeff n) hG
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        by_cases hj0 : j = 0
        · subst j
          have hi' : i' = n := by omega
          subst i'
          obtain ⟨c', hc'⟩ := ih n 0 (by omega) (Fin.tail l)
          refine ⟨fun α β => x0 (Sum.inl (α 0, l 0)) * c' (Fin.tail α) β, ?_⟩
          intro B _ _ u v
          let l0 := l 0
          let l' : Fin n → Fin 6 := Fin.tail l
          let A0 : B := ∑ p : Fin (a + 1),
            algebraMap ℂ B (x0 (Sum.inl (p, l0))) * u p
          let N0 : B := ∑ q : Fin (b + 1),
            algebraMap ℂ B (x0 (Sum.inr (q, l0))) * v q
          let G : Polynomial B := ∏ r : Fin n,
            (Polynomial.C (∑ p : Fin (a + 1),
                algebraMap ℂ B (x0 (Sum.inl (p, l' r))) * u p) +
              Polynomial.C (∑ q : Fin (b + 1),
                algebraMap ℂ B (x0 (Sum.inr (q, l' r))) * v q) * Polynomial.X)
          have hG : G.coeff 0 =
              ∑ α' : Fin n → Fin (a + 1), ∑ β : Fin 0 → Fin (b + 1),
                algebraMap ℂ B (c' α' β) *
                  ((∏ r : Fin n, u (α' r)) * ∏ r : Fin 0, v (β r)) := by
            dsimp only [G, l']
            exact hc' B u v
          have hprod : (∏ r : Fin (n + 1),
              (Polynomial.C (∑ p : Fin (a + 1),
                  algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
                Polynomial.C (∑ q : Fin (b + 1),
                  algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)) =
              (Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G := by
            rw [Fin.prod_univ_succ]
            rfl
          have hcoeff_mul0 :
              ((Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G).coeff 0 =
                A0 * G.coeff 0 := by
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            have hsecond : Polynomial.C N0 * Polynomial.X * G =
                (Polynomial.C N0 * G) * Polynomial.X := by
              rw [mul_assoc, mul_comm Polynomial.X G, ← mul_assoc]
            rw [hsecond, Polynomial.coeff_mul_X_zero]
            simp
          change (∏ r : Fin (n + 1),
              (Polynomial.C (∑ p : Fin (a + 1),
                  algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
                Polynomial.C (∑ q : Fin (b + 1),
                  algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)).coeff 0 =
            ∑ α : Fin (n + 1) → Fin (a + 1), ∑ β : Fin 0 → Fin (b + 1),
              algebraMap ℂ B (x0 (Sum.inl (α 0, l 0)) * c' (Fin.tail α) β) *
                ((∏ r : Fin (n + 1), u (α r)) * ∏ r : Fin 0, v (β r))
          rw [hprod, hcoeff_mul0]
          exact mul_sum_u_expand a b x0 n 0 l0 c' B u v (G.coeff 0) hG
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have hij' : i' + (j' + 1) = n := by omega
          have hi'j' : (i' + 1) + j' = n := by omega
          obtain ⟨c1, hc1⟩ := ih i' (j' + 1) hij' (Fin.tail l)
          obtain ⟨c2, hc2⟩ := ih (i' + 1) j' hi'j' (Fin.tail l)
          refine ⟨fun α β =>
              (x0 (Sum.inl (α 0, l 0)) * c1 (Fin.tail α) β) +
              (x0 (Sum.inr (β 0, l 0)) * c2 α (Fin.tail β)), ?_⟩
          intro B _ _ u v
          let l0 := l 0
          let l' : Fin n → Fin 6 := Fin.tail l
          let A0 : B := ∑ p : Fin (a + 1),
            algebraMap ℂ B (x0 (Sum.inl (p, l0))) * u p
          let N0 : B := ∑ q : Fin (b + 1),
            algebraMap ℂ B (x0 (Sum.inr (q, l0))) * v q
          let G : Polynomial B := ∏ r : Fin n,
            (Polynomial.C (∑ p : Fin (a + 1),
                algebraMap ℂ B (x0 (Sum.inl (p, l' r))) * u p) +
              Polynomial.C (∑ q : Fin (b + 1),
                algebraMap ℂ B (x0 (Sum.inr (q, l' r))) * v q) * Polynomial.X)
          have hG1 : G.coeff (j' + 1) =
              ∑ α' : Fin i' → Fin (a + 1), ∑ β : Fin (j' + 1) → Fin (b + 1),
                algebraMap ℂ B (c1 α' β) *
                  ((∏ r : Fin i', u (α' r)) * ∏ r : Fin (j' + 1), v (β r)) := by
            dsimp only [G, l']
            exact hc1 B u v
          have hG2 : G.coeff j' =
              ∑ α : Fin (i' + 1) → Fin (a + 1), ∑ β' : Fin j' → Fin (b + 1),
                algebraMap ℂ B (c2 α β') *
                  ((∏ r : Fin (i' + 1), u (α r)) * ∏ r : Fin j', v (β' r)) := by
            dsimp only [G, l']
            exact hc2 B u v
          have hprod : (∏ r : Fin (n + 1),
              (Polynomial.C (∑ p : Fin (a + 1),
                  algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
                Polynomial.C (∑ q : Fin (b + 1),
                  algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)) =
              (Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G := by
            rw [Fin.prod_univ_succ]
            rfl
          have hcoeff_mul :
              ((Polynomial.C A0 + Polynomial.C N0 * Polynomial.X) * G).coeff (j' + 1) =
                A0 * G.coeff (j' + 1) + N0 * G.coeff j' := by
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
            have hsecond : Polynomial.C N0 * Polynomial.X * G =
                (Polynomial.C N0 * G) * Polynomial.X := by
              rw [mul_assoc, mul_comm Polynomial.X G, ← mul_assoc]
            rw [hsecond, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
          change (∏ r : Fin (n + 1),
              (Polynomial.C (∑ p : Fin (a + 1),
                  algebraMap ℂ B (x0 (Sum.inl (p, l r))) * u p) +
                Polynomial.C (∑ q : Fin (b + 1),
                  algebraMap ℂ B (x0 (Sum.inr (q, l r))) * v q) * Polynomial.X)).coeff (j' + 1) =
            ∑ α : Fin (i' + 1) → Fin (a + 1), ∑ β : Fin (j' + 1) → Fin (b + 1),
              algebraMap ℂ B
                  ((x0 (Sum.inl (α 0, l 0)) * c1 (Fin.tail α) β) +
                    (x0 (Sum.inr (β 0, l 0)) * c2 α (Fin.tail β))) *
                ((∏ r : Fin (i' + 1), u (α r)) * ∏ r : Fin (j' + 1), v (β r))
          rw [hprod, hcoeff_mul]
          have hu := mul_sum_u_expand a b x0 i' (j' + 1) l0 c1 B u v (G.coeff (j' + 1)) hG1
          have hv := mul_sum_v_expand a b x0 (i' + 1) j' l0 c2 B u v (G.coeff j') hG2
          rw [hu, hv]
          simp only [map_add, add_mul, Finset.sum_add_distrib]
          rfl

/-- Expansion of the binary-form coefficients of a homogeneous cubic in the coordinates `u` and
`v`. -/
@[blueprint "HodgeAtoms.binCoeff_expansion"]
theorem binCoeff_expansion (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x0 : ParamIdx a b → ℂ) (i j : ℕ) (hij : i + j = 3) :
    ∃ c : (Fin i → Fin (a + 1)) → (Fin j → Fin (b + 1)) → ℂ,
      ∀ (B : Type) [CommRing B] [Algebra ℂ B]
        (u : Fin (a + 1) → B) (v : Fin (b + 1) → B),
        binCoeff a b F B (fun ι => algebraMap ℂ B (x0 ι)) u v j =
          ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
            algebraMap ℂ B (c α β) *
              ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
  classical
  have hF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  have hdeg3 : ∀ m ∈ F.support, Finsupp.degree m = 3 := by
    intro m hm
    have hdeg := hF.degree_eq_sum_deg_support hm
    rw [Finsupp.degree_apply]
    exact hdeg.symm
  let tupleOf : ∀ m : Fin 6 →₀ ℕ, m ∈ F.support → Fin 3 → Fin 6 := fun m hm =>
    Classical.choose (monomial_eq_prod_X_of_degree 3 m (hdeg3 m hm))
  have tupleOf_spec : ∀ m (hm : m ∈ F.support),
      (MvPolynomial.monomial m (1 : ℂ) : MvPolynomial (Fin 6) ℂ) =
        ∏ r : Fin 3, MvPolynomial.X (tupleOf m hm r) := fun m hm =>
    Classical.choose_spec (monomial_eq_prod_X_of_degree 3 m (hdeg3 m hm))
  let cOf : ∀ m : Fin 6 →₀ ℕ, m ∈ F.support →
      (Fin i → Fin (a + 1)) → (Fin j → Fin (b + 1)) → ℂ := fun m hm =>
    Classical.choose
      (prod_linear_coeff_expansion a b x0 3 i j hij (tupleOf m hm))
  have cOf_spec : ∀ m (hm : m ∈ F.support)
      (B : Type) [CommRing B] [Algebra ℂ B]
      (u : Fin (a + 1) → B) (v : Fin (b + 1) → B),
      (∏ r : Fin 3,
        (Polynomial.C (∑ p : Fin (a + 1),
            algebraMap ℂ B (x0 (Sum.inl (p, tupleOf m hm r))) * u p) +
          Polynomial.C (∑ q : Fin (b + 1),
            algebraMap ℂ B (x0 (Sum.inr (q, tupleOf m hm r))) * v q) * Polynomial.X)).coeff j =
        ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
          algebraMap ℂ B (cOf m hm α β) *
            ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := fun m hm B _ _ u v =>
    Classical.choose_spec
      (prod_linear_coeff_expansion a b x0 3 i j hij (tupleOf m hm)) B u v
  refine ⟨fun α β => ∑ x ∈ F.support.attach, F.coeff x.1 * cOf x.1 x.2 α β, ?_⟩
  intro B _ _ u v
  let g : Fin 6 → Polynomial B := fun l =>
    Polynomial.C (∑ p : Fin (a + 1),
        algebraMap ℂ B (x0 (Sum.inl (p, l))) * u p) +
      Polynomial.C (∑ q : Fin (b + 1),
        algebraMap ℂ B (x0 (Sum.inr (q, l))) * v q) * Polynomial.X
  have hbin : binCoeff a b F B (fun ι => algebraMap ℂ B (x0 ι)) u v j =
      (MvPolynomial.aeval (R := ℂ) g F : Polynomial B).coeff j := by
    rw [binCoeff_eq_aeval]
  have hterm : ∀ m (hm : m ∈ F.support),
      (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (F.coeff m)) :
          Polynomial B).coeff j =
        ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
          algebraMap ℂ B (F.coeff m * cOf m hm α β) *
            ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
    intro m hm
    have hm_coeff :
        (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (F.coeff m)) :
            Polynomial B).coeff j =
          algebraMap ℂ B (F.coeff m) *
            (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (1 : ℂ)) :
              Polynomial B).coeff j := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul]
      have hC : (algebraMap ℂ (Polynomial B) (F.coeff m)) =
          Polynomial.C (algebraMap ℂ B (F.coeff m)) :=
        Polynomial.algebraMap_apply (F.coeff m)
      rw [hC, Polynomial.coeff_C_mul]
    have hprodg :
        (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (1 : ℂ)) :
            Polynomial B) =
          ∏ r : Fin 3, g (tupleOf m hm r) := by
      rw [tupleOf_spec m hm]
      simp only [map_prod, MvPolynomial.aeval_X]
    have hcoeff_g :
        (∏ r : Fin 3, g (tupleOf m hm r)).coeff j =
          ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
            algebraMap ℂ B (cOf m hm α β) *
              ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
      dsimp only [g]
      exact cOf_spec m hm B u v
    calc
      (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (F.coeff m)) :
          Polynomial B).coeff j =
          algebraMap ℂ B (F.coeff m) *
            (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (1 : ℂ)) :
              Polynomial B).coeff j := hm_coeff
      _ = algebraMap ℂ B (F.coeff m) *
            (∏ r : Fin 3, g (tupleOf m hm r)).coeff j := by rw [hprodg]
      _ = algebraMap ℂ B (F.coeff m) *
            ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
              algebraMap ℂ B (cOf m hm α β) *
                ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by rw [hcoeff_g]
      _ = ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
            algebraMap ℂ B (F.coeff m * cOf m hm α β) *
              ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro α _
            apply Finset.sum_congr rfl
            intro β _
            rw [map_mul]
            ring
  have hbin_eq : binCoeff a b F B (fun ι => algebraMap ℂ B (x0 ι)) u v j =
      ∑ m ∈ F.support,
        (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (F.coeff m)) :
          Polynomial B).coeff j := by
    conv_lhs =>
      rw [hbin, ← MvPolynomial.support_sum_monomial_coeff F]
      simp only [map_sum, Polynomial.finsetSum_coeff]
  rw [hbin_eq]
  rw [← Finset.sum_attach F.support
    (fun m => (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial m (F.coeff m)) :
      Polynomial B).coeff j)]
  calc
    (∑ x ∈ F.support.attach,
        (MvPolynomial.aeval (R := ℂ) g (MvPolynomial.monomial x.1 (F.coeff x.1)) :
          Polynomial B).coeff j) =
        ∑ x ∈ F.support.attach,
          ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
            algebraMap ℂ B (F.coeff x.1 * cOf x.1 x.2 α β) *
              ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hterm x.1 x.2
    _ = ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
          ∑ x ∈ F.support.attach,
            algebraMap ℂ B (F.coeff x.1 * cOf x.1 x.2 α β) *
              ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α _
          rw [Finset.sum_comm]
    _ = ∑ α : Fin i → Fin (a + 1), ∑ β : Fin j → Fin (b + 1),
          algebraMap ℂ B (∑ x ∈ F.support.attach, F.coeff x.1 * cOf x.1 x.2 α β) *
            ((∏ r : Fin i, u (α r)) * ∏ r : Fin j, v (β r)) := by
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro β _
          rw [← Finset.sum_mul]
          congr 1
          rw [map_sum]

end HodgeAtoms
