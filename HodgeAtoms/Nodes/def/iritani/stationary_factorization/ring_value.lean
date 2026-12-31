module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {G I D V : Type*} [AddCommMonoid G] {T : TwistData G}
    [LinearOrder I] [AddCommGroup V] [Module ℂ V]

/-- The coefficient of `z ^ n` at the exponent `g` of `M(τ)v`, written over a signed convolution
ring. Here `x i` are the coordinates of `τ`, `w k t` those of the coefficient of `z ^ k` of `v`,
`E d` is the Novikov monomial with its character, and `S t (d, P) j` is the coefficient of
`Q ^ d t ^ P z ^ (-j)` of the fundamental solution applied to the basis vector `t`. -/
def twistValue (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V) (x : I → TwistSeries T)
    (w : ℕ → I → TwistSeries T) (n : ℤ) (g : G) : V :=
  ∑ᶠ q : (D × (I →₀ ℕ)) × (ℕ × I), if n ≤ (q.2.1 : ℤ) then
    (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff g •
      S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0

/-- The conditions under which the sums defining `twistValue` are finite: a rank which is
nonnegative on the exponents and positive on those of `x`, finitely many Novikov monomials at each
exponent, and bounded degree in `z` at each exponent. -/
structure TwistFinite (rk : G →+ ℤ) (E : D → TwistSeries T) (x : I → TwistSeries T)
    (w : ℕ → I → TwistSeries T) : Prop where
  nonneg : ∀ g ∈ T.K, 0 ≤ rk g
  finite_E : ∀ g, {d | (E d).coeff g ≠ 0}.Finite
  pos_x : ∀ i g, (x i).coeff g ≠ 0 → 0 < rk g
  bound_w : ∀ g, ∃ M, ∀ k, M ≤ k → ∀ t, (w k t).coeff g = 0

theorem twistValue_def (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (x : I → TwistSeries T) (w : ℕ → I → TwistSeries T) (n : ℤ) (g : G) :
    twistValue E S x w n g = ∑ᶠ q : (D × (I →₀ ℕ)) × (ℕ × I), if n ≤ (q.2.1 : ℤ) then
      (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff g •
        S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0 := by
  rfl

variable {rk : G →+ ℤ} {E : D → TwistSeries T} {x : I → TwistSeries T}
    {w : ℕ → I → TwistSeries T}

/-- The exponents of a monomial of degree `n` in letters of positive rank have rank at least
`n`. -/
theorem degree_le_rank_of_superMonomial (hx : ∀ i g, (x i).coeff g ≠ 0 → 0 < rk g)
    (P : I →₀ ℕ) : ∀ g, (superMonomial x P).coeff g ≠ 0 → (P.degree : ℤ) ≤ rk g := by
  refine superMonomial_induction (p := fun P => ∀ g, (superMonomial x P).coeff g ≠ 0 →
    (P.degree : ℤ) ≤ rk g) ?_ ?_ P
  · intro g hg
    rw [superMonomial_zero, TwistSeries.coeff_one] at hg
    have h0 : g = 0 := by
      by_contra h
      exact hg (ite_eq_right h)
    rw [h0, map_zero, map_zero]
    rfl
  · intro P i hi ih g hg
    rw [superMonomial_add_single_of_le x P i hi] at hg
    obtain ⟨p, hp, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ g hg
    obtain ⟨-, -, h3⟩ := (T.mem_anti _ _).mp hp
    rw [← h3, map_add, map_add, Finsupp.degree_single]
    have h4 := hx i _ h1
    have h5 := ih _ h2
    push_cast
    omega

/-- At each exponent only finitely many classes, monomials and degrees in `z` contribute, after
multiplication by any series on the right. -/
theorem TwistFinite.exists_finset [Finite I] (h : TwistFinite rk E x w) (g : G) :
    ∃ F : Finset ((D × (I →₀ ℕ)) × (ℕ × I)), ∀ q ∉ F, ∀ f : TwistSeries T,
      (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2 * f).coeff g = 0 := by
  classical
  have := Fintype.ofFinite I
  choose M hM using h.bound_w
  let A : Finset (G × G) := T.anti g
  let A₁ : Finset (G × G) := A.biUnion fun p => T.anti p.1
  let A₂ : Finset (G × G) := A₁.biUnion fun p => T.anti p.1
  let F₁ : Finset D := A₂.biUnion fun p => (h.finite_E p.1).toFinset
  let N : ℕ := A₁.sup fun p => (rk p.2).toNat
  let F₂ : Finset (I →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := I) N).toFinset
  let K : ℕ := A₂.sup fun p => M p.2
  refine ⟨(F₁ ×ˢ F₂) ×ˢ (Finset.range K ×ˢ Finset.univ), ?_⟩
  rintro ⟨⟨d, P⟩, ⟨k, t⟩⟩ hq f
  by_contra hne
  obtain ⟨p, hp, h1, -⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ g hne
  obtain ⟨p', hp', h2, h3⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ p.1 h1
  obtain ⟨p'', hp'', h4, h5⟩ := TwistSeries.exists_of_coeff_mul_ne_zero _ _ p'.1 h2
  have hA₁ : p' ∈ A₁ := Finset.mem_biUnion.mpr ⟨p, hp, hp'⟩
  have hA₂ : p'' ∈ A₂ := Finset.mem_biUnion.mpr ⟨p', hA₁, hp''⟩
  refine hq (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩,
    Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩)
  · exact Finset.mem_biUnion.mpr ⟨p'', hA₂, (Set.Finite.mem_toFinset _).mpr h4⟩
  · refine (Set.Finite.mem_toFinset _).mpr ?_
    show P.degree ≤ N
    have h6 := degree_le_rank_of_superMonomial h.pos_x P _ h3
    have h7 : (rk p'.2).toNat ≤ N := Finset.le_sup (f := fun p : G × G => (rk p.2).toNat) hA₁
    omega
  · refine Finset.mem_range.mpr ?_
    by_contra hk
    rw [not_lt] at hk
    exact h5 (hM p''.2 k ((Finset.le_sup (f := fun p : G × G => M p.2) hA₂).trans hk) t)

theorem TwistFinite.exists_finset_coeff [Finite I] (h : TwistFinite rk E x w) (g : G) :
    ∃ F : Finset ((D × (I →₀ ℕ)) × (ℕ × I)), ∀ q ∉ F,
      (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff g = 0 := by
  obtain ⟨F, hF⟩ := h.exists_finset g
  exact ⟨F, fun q hq => by simpa only [mul_one] using hF q hq 1⟩

/-- `twistValue` as a finite sum over any set of indices containing the contributing ones. -/
theorem twistValue_eq_sum (E : D → TwistSeries T) (S : I → D × (I →₀ ℕ) → ℕ → V)
    (x : I → TwistSeries T) (w : ℕ → I → TwistSeries T) (n : ℤ) (g : G)
    (F : Finset ((D × (I →₀ ℕ)) × (ℕ × I)))
    (hF : ∀ q ∉ F, (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff g = 0) :
    twistValue E S x w n g = ∑ q ∈ F, if n ≤ (q.2.1 : ℤ) then
      (E q.1.1 * w q.2.1 q.2.2 * superMonomial x q.1.2).coeff g •
        S q.2.2 q.1 ((q.2.1 : ℤ) - n).toNat else 0 := by
  rw [twistValue_def]
  refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
  by_contra h
  refine hq ?_
  show (if n ≤ (q.2.1 : ℤ) then _ • _ else (0 : V)) = 0
  rw [hF q h, zero_smul, ite_self]

/-- The image of a monomial under a homomorphism of algebras. -/
theorem map_superMonomial {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
    (f : R →+* R') (x : I → R) (P : I →₀ ℕ) :
    f (superMonomial x P) = superMonomial (fun i => f (x i)) P := by
  rw [superMonomial_def, superMonomial_def, map_list_prod, List.map_map]
  rfl

/-- `twistValue` commutes with changes of exponents. -/
theorem twistValue_push {G' : Type*} [AddCommMonoid G'] {T' : TwistData G'}
    (Φ : TwistKernel T T') [Finite I] (h : TwistFinite rk E x w)
    (S : I → D × (I →₀ ℕ) → ℕ → V) (n : ℤ) {q : G'} (hq : q ∈ T'.K ∧ T'.good q) :
    twistValue (fun d => Φ.hom (E d)) S (fun i => Φ.hom (x i)) (fun k t => Φ.hom (w k t)) n q =
      ∑ p ∈ Φ.src q, Φ.ker p q • twistValue E S x w n p := by
  choose F hF using h.exists_finset_coeff
  let F' := (Φ.src q).biUnion F
  have hmap : ∀ r : (D × (I →₀ ℕ)) × (ℕ × I),
      (Φ.hom (E r.1.1) * Φ.hom (w r.2.1 r.2.2) *
        superMonomial (fun i => Φ.hom (x i)) r.1.2).coeff q =
      ∑ p ∈ Φ.src q, Φ.ker p q *
        (E r.1.1 * w r.2.1 r.2.2 * superMonomial x r.1.2).coeff p := by
    intro r
    rw [← Φ.hom_coeff _ hq, map_mul, map_mul]
    congr 2
    exact (map_superMonomial Φ.hom.toRingHom x r.1.2).symm
  have h1 : ∀ p ∈ Φ.src q, ∀ r ∉ F',
      (E r.1.1 * w r.2.1 r.2.2 * superMonomial x r.1.2).coeff p = 0 := fun p hp r hr =>
    hF p r fun h => hr (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
  have h2 : ∑ p ∈ Φ.src q, Φ.ker p q • twistValue E S x w n p =
      ∑ p ∈ Φ.src q, ∑ r ∈ F', Φ.ker p q • (if n ≤ (r.2.1 : ℤ) then
        (E r.1.1 * w r.2.1 r.2.2 * superMonomial x r.1.2).coeff p •
          S r.2.2 r.1 ((r.2.1 : ℤ) - n).toNat else 0) :=
    Finset.sum_congr rfl fun p hp => by
      rw [twistValue_eq_sum E S x w n p F' (h1 p hp), Finset.smul_sum]
  have h3 : ∀ r ∉ F', (Φ.hom (E r.1.1) * Φ.hom (w r.2.1 r.2.2) *
      superMonomial (fun i => Φ.hom (x i)) r.1.2).coeff q = 0 := fun r hr => by
    rw [hmap r]
    exact Finset.sum_eq_zero fun p hp => by rw [h1 p hp r hr, mul_zero]
  rw [h2, Finset.sum_comm, twistValue_eq_sum (fun d => Φ.hom (E d)) S (fun i => Φ.hom (x i))
    (fun k t => Φ.hom (w k t)) n q F' h3]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hn : n ≤ (r.2.1 : ℤ)
  · rw [ite_eq_left hn, hmap r, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => by rw [ite_eq_left hn, smul_smul]
  · rw [ite_eq_right hn]
    exact (Finset.sum_eq_zero fun p _ => by rw [ite_eq_right hn, smul_zero]).symm

end

end HodgeAtoms
