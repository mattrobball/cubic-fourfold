module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_order
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_0
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyBasis
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

public section

namespace HodgeAtoms.QRR

/-- For finitely many variables, a fixed monomial coordinate is well defined at every
sufficiently high stage, uniformly in the two representatives. -/
theorem polyBasis_repr_eq_of_eventually_mk_eq {Γ J : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (i : PolyIndex Γ degx) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f g : Poly Γ degx,
      Ideal.Quotient.mk (filtration ω degx pos n) f =
        Ideal.Quotient.mk (filtration ω degx pos n) g →
      (polyBasis Γ degx).repr f i = (polyBasis Γ degx).repr g i := by
  classical
  have word : ∀ (a : ℕ) (d : Γ) (l : List J),
      let x := polyMonomial Γ degx a d * (l.map (polyVar Γ degx)).prod
      x = 0 ∨ ∃ (m : evenVar degx →₀ ℕ) (s : Finset (oddVar degx)),
        m.degree + s.card = l.length ∧
        (x = polyBasis Γ degx ((a, d), (m, s)) ∨
          x = -polyBasis Γ degx ((a, d), (m, s))) := by
    have var : ∀ j : J, ∃ (m : evenVar degx →₀ ℕ) (s : Finset (oddVar degx)),
        m.degree + s.card = 1 ∧ polyVar Γ degx j = polyBasis Γ degx ((0, 0), (m, s)) := by
      intro j
      have h1 : AddMonoidAlgebra.basis (ℕ × Γ) ℂ (0, 0) = 1 := by simp; rfl
      by_cases hj : Even (degx j)
      · refine ⟨Finsupp.single ⟨j, hj⟩ 1, ∅, by simp, ?_⟩
        rw [polyBasis_apply, extBasis_empty, h1, polyVar_even_tmul degx j hj]
        simp [MvPolynomial.X]
        rfl
      · have ho := Int.not_even_iff_odd.mp hj
        refine ⟨0, {⟨j, ho⟩}, by simp, ?_⟩
        rw [polyBasis_apply, extBasis_singleton, h1, polyVar_odd_tmul degx j ho]
        simp
        rfl
    intro a d l
    dsimp only
    induction l with
    | nil =>
      refine Or.inr ⟨0, ∅, by simp, Or.inl ?_⟩
      rw [List.map_nil, List.prod_nil, mul_one, polyBasis_apply, extBasis_empty]
      have h2 : MvPolynomial.basisMonomials {j : J // Even (degx j)} ℂ 0 = 1 := by simp
      rw [h2, AddMonoidAlgebra.basis_apply]
      rfl
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, polyMonomial_comm degx a d
        (polyVar Γ degx j), mul_assoc, List.length_cons]
      obtain ⟨u, t, hut, hj⟩ := var j
      rw [hj]
      rcases ih with hz | ⟨m, s, hms, he⟩
      · left; rw [hz, mul_zero]
      rcases polyBasis_mul degx ((0, 0) : ℕ × Γ) (a, d) u m t s with ⟨hd, hp⟩ | hp
      · right
        refine ⟨u + m, t ∪ s, ?_, ?_⟩
        · rw [map_add, Finset.card_union_of_disjoint hd]
          omega
        · rw [show ((0, 0) : ℕ × Γ) + (a, d) = (a, d) from zero_add _] at hp
          rcases he with he | he
          · rw [he]; exact hp
          · rw [he, mul_neg]
            rcases hp with hp | hp
            · exact Or.inr (congrArg Neg.neg hp)
            · left; rw [hp, neg_neg]
      · left
        rcases he with he | he
        · rw [he, hp]
        · rw [he, mul_neg, hp, neg_zero]
  obtain ⟨k, hk⟩ := exists_nat_gt ((i.1.1 : ℝ) + ω i.1.2 +
    ((i.2.1.degree + i.2.2.card : ℕ) : ℝ))
  refine ⟨max k (Finset.univ.sup pos), ?_⟩
  intro n hn f g hfg
  obtain ⟨hkn, hpos⟩ := max_le_iff.mp hn
  have hx : f - g ∈ TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)) :=
    Ideal.Quotient.eq.mp hfg
  have high : f - g ∈ polyOrder ω degx ((n + 1 : ℕ) : ℝ) := by
    refine TwoSidedIdeal.span_induction
      (p := fun x _ => x ∈ polyOrder ω degx ((n + 1 : ℕ) : ℝ)) (fun y hy => ?_)
      (zero_mem _) (fun x y _ _ hx hy => add_mem hx hy) (fun x _ hx => neg_mem hx)
      (fun a x _ hx => ?_) (fun b x _ hx => ?_) hx
    · have h00 := hω0 0
      rw [polyOrder_def]
      rcases hy with rfl | ⟨d, hd, rfl⟩ | ⟨l, hl, -, rfl⟩ | ⟨j, hj, rfl⟩
      · refine Submodule.subset_span ⟨n + 1, 0, [], ?_, by simp⟩
        simp only [List.length_nil, Nat.cast_zero, add_zero]
        linarith
      · refine Submodule.subset_span ⟨0, d, [], ?_, by simp⟩
        simpa using hd
      · refine Submodule.subset_span ⟨0, 0, l, ?_, by rw [polyMonomial_zero_zero, one_mul]⟩
        have h : ((n + 1 : ℕ) : ℝ) ≤ l.length := by exact_mod_cast hl
        linarith
      · exact False.elim ((Nat.not_succ_le_self n)
          (hj.trans ((Finset.le_sup (f := pos) (Finset.mem_univ j)).trans hpos)))
    · have h := polyOrder_mul ω degx hω (mem_polyOrder_zero degx hω hω0 a) hx
      rwa [zero_add] at h
    · have h := polyOrder_mul ω degx hω hx (mem_polyOrder_zero degx hω hω0 b)
      rwa [add_zero] at h
  rw [polyOrder_def] at high
  apply sub_eq_zero.mp
  rw [← Finsupp.sub_apply, ← map_sub]
  refine Submodule.span_induction (p := fun x _ => (polyBasis Γ degx).repr x i = 0)
    ?_ (by simp) (by intro x y _ _ hx hy; simp [hx, hy])
    (by intro c x _ h; simp [h]) high
  rintro _ ⟨a, d, l, hl, rfl⟩
  rcases word a d l with hz | ⟨m, s, hlen, he⟩
  · rw [hz]; simp
  have hne : ((a, d), (m, s)) ≠ i := by
    rintro rfl
    simp only [hlen] at hk
    have h : (k : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at hl
    linarith
  rcases he with he | he <;> simp [he, hne]

end HodgeAtoms.QRR

