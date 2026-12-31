module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion

-- The existence proof computes in the underlying submodule quotients.
import all TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

public section

open scoped DirectSum

universe u

namespace HodgeAtoms.BlowupCoefficientRings

private theorem laurent_eq_sum_monomials {R : Type u} [CommRing R]
    (f : LaurentPolynomial (Polynomial R)) :
    f = ∑ k ∈ f.coeff.support, ∑ j ∈ (f.coeff k).support,
      ((f.coeff k).coeff j) • (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) := by
  apply LaurentPolynomial.ext
  intro k
  rw [AddMonoidAlgebra.coeff_sum]
  change _ = (Finsupp.applyAddHom (M := Polynomial R) k) (∑ x ∈ f.coeff.support, _)
  rw [map_sum]
  trans (∑ k' ∈ f.coeff.support, if k' = k then f.coeff k' else 0)
  · by_cases hk : k ∈ f.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hk
      · intro k' hk'; rw [ite_eq_right]; intro (h : k' = k); exact hk (h ▸ hk')
  · refine Finset.sum_congr rfl fun k' _ => ?_
    change _ = AddMonoidAlgebra.coeff (∑ j ∈ (f.coeff k').support,
      ((f.coeff k').coeff j) • (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k')) k
    rw [AddMonoidAlgebra.coeff_sum]
    change _ = (Finsupp.applyAddHom (M := Polynomial R) k) (∑ j ∈ (f.coeff k').support, _)
    rw [map_sum]
    have hinner : ∀ j : ℕ,
        (AddMonoidAlgebra.coeff (((f.coeff k').coeff j) •
          (LaurentPolynomial.C (Polynomial.X ^ j : Polynomial R) * LaurentPolynomial.T k')) k) =
        if k' = k then ((f.coeff k').coeff j) • Polynomial.X ^ j else 0 := by
      intro j
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      change ((f.coeff k').coeff j) •
        ((AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X ^ j) *
          AddMonoidAlgebra.single k' (1 : Polynomial R)).coeff k) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
    simp only [Finsupp.applyAddHom_apply]
    simp_rw [hinner]
    split_ifs with hk'
    · conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (f.coeff k')]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul]
    · simp

private theorem laurent_gl_one {R : Type u} [CommRing R] (degZ degA : ℤ) :
    ∀ (k : ℤ) (j : ℕ), (((1 : LaurentPolynomial (Polynomial R)).coeff k).coeff j) ≠ 0 →
      (j : ℤ) * degZ + k * degA = 0 := by
  intro k j hne
  change ((AddMonoidAlgebra.single (0 : ℤ) (1 : Polynomial R)).coeff k).coeff j ≠ 0 at hne
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with hk
  · subst hk
    rw [Polynomial.coeff_one] at hne
    split_ifs at hne with hj
    · subst hj; simp
    · exact absurd rfl hne
  · simp at hne

private theorem laurent_gl_z {R : Type u} [CommRing R] (degZ degA : ℤ) :
    ∀ (k : ℤ) (j : ℕ), (((LaurentPolynomial.C (Polynomial.X : Polynomial R)).coeff k).coeff j) ≠ 0 →
      (j : ℤ) * degZ + k * degA = degZ := by
  intro k j hne
  change ((AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X : Polynomial R)).coeff k).coeff j ≠ 0 at hne
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with hk
  · subst hk
    rw [Polynomial.coeff_X] at hne
    split_ifs at hne with hj
    · subst hj; simp
    · exact absurd rfl hne
  · simp at hne

private theorem laurent_gl_a {R : Type u} [CommRing R] (degZ degA : ℤ) (k0 : ℤ) :
    ∀ (k : ℤ) (j : ℕ), (((LaurentPolynomial.T k0 : LaurentPolynomial (Polynomial R)).coeff k).coeff j) ≠ 0 →
      (j : ℤ) * degZ + k * degA = k0 * degA := by
  intro k j hne
  change ((AddMonoidAlgebra.single k0 (1 : Polynomial R)).coeff k).coeff j ≠ 0 at hne
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with hk
  · subst hk
    rw [Polynomial.coeff_one] at hne
    split_ifs at hne with hj
    · subst hj; simp
    · exact absurd rfl hne
  · simp at hne

/- For `LaurentPolynomial (Polynomial R) = R[z][a,a⁻¹]`, the coefficient at `a^k`
   is a polynomial in `z` with nonnegative exponents. The hypothesis `hx` says
   every monomial `z^j * a^k` in `x` has the induced degree `j * degZ + k * degA`. -/
private theorem laurent_gl_low {R : Type u} [CommRing R] (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0) {u : ℤ} {x : LaurentPolynomial (Polynomial R)}
    (hx : ∀ (k : ℤ) (j : ℕ), (x.coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = u) :
    ∀ k : ℤ, x.coeff k ≠ 0 → -(u.toNat : ℤ) ≤ k := by
  intro k hk
  have hex : ∃ j : ℕ, (x.coeff k).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk
    ext j
    exact hall j
  obtain ⟨j, hj⟩ := hex
  have hdeg := hx k j hj
  have hj0 : (0 : ℤ) ≤ (j : ℤ) * degZ := mul_nonneg (Nat.cast_nonneg j) (le_of_lt hdegZ)
  have ha1 : (1 : ℤ) ≤ -degA := by omega
  by_cases hk0 : 0 ≤ k
  · omega
  · have h1 : k * (-degA) ≤ k := by nlinarith
    have h2 : k * (-degA) = -(k * degA) := by ring
    omega

private theorem laurent_il_mul_left {R : Type u} [CommRing R] (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0) (v : ℤ) (n : ℕ)
    (f g : LaurentPolynomial (Polynomial R))
    (hg : ∀ (k : ℤ) (j : ℕ), (g.coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = v)
    (hf : ∀ k : ℤ, k < ((n + v.toNat : ℕ) : ℤ) → f.coeff k = 0) :
    ∀ k : ℤ, k < (n : ℤ) → (f * g).coeff k = 0 := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro k1 _
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro k2 hk2
  split_ifs with h12
  · have hk2_ne : g.coeff k2 ≠ 0 := Finsupp.mem_support_iff.mp hk2
    have hk2_ge : -(v.toNat : ℤ) ≤ k2 := laurent_gl_low degZ hdegZ degA hdegA hg k2 hk2_ne
    have hk1_lt : k1 < ((n + v.toNat : ℕ) : ℤ) := by push_cast; omega
    rw [hf k1 hk1_lt, zero_mul]
  · rfl

private theorem laurent_ι_deg {R : Type u} [CommRing R] {K0 : Type u} [CommRing K0] [Algebra R K0]
    (degZ degA : ℤ)
    (GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)))
    (hGL : ∀ w f, f ∈ GL w ↔ ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = w)
    (ι : LaurentPolynomial (Polynomial R) →ₐ[R] K0)
    (w : ℤ) (toK0Lin : GL w →ₗ[R] K0)
    (hmonom : ∀ (k : ℤ) (j : ℕ), (j : ℤ) * degZ + k * degA = w →
        ∀ (hm : LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k ∈ GL w),
      ι (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) = toK0Lin ⟨_, hm⟩)
    (f : GL w) :
    ι (f : LaurentPolynomial (Polynomial R)) = toK0Lin f := by
  have hf_eq := laurent_eq_sum_monomials f.1
  have hdeg_mem : ∀ k ∈ f.1.coeff.support, ∀ j ∈ (f.1.coeff k).support,
      (j : ℤ) * degZ + k * degA = w := fun k _ j hj =>
    (hGL w f.1).mp f.2 k j (Polynomial.mem_support_iff.mp hj)
  have hmem : ∀ k ∈ f.1.coeff.support, ∀ j ∈ (f.1.coeff k).support,
      LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k ∈ GL w := by
    intro k hk j hj
    have hdeg : (j : ℤ) * degZ + k * degA = w := hdeg_mem k hk j hj
    rw [hGL]
    intro k' j' hne
    change ((AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X ^ j) *
      AddMonoidAlgebra.single k (1 : Polynomial R)).coeff k').coeff j' ≠ 0 at hne
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    split_ifs at hne with hk'
    · subst hk'
      rw [Polynomial.coeff_X_pow] at hne
      split_ifs at hne with hj'
      · subst hj'; exact hdeg
      · exact absurd rfl hne
    · simp at hne
  let term (k : ℤ) (j : ℕ) (h : LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k ∈ GL w) : GL w :=
    ((f.1.coeff k).coeff j) • ⟨LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k, h⟩
  have hf_gl : f = ∑ k ∈ f.1.coeff.support.attach, ∑ j ∈ (f.1.coeff k.1).support.attach,
      term k.1 j.1 (hmem k.1 k.2 j.1 j.2) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    trans (∑ k ∈ f.1.coeff.support, ∑ j ∈ (f.1.coeff k).support,
      ((f.1.coeff k).coeff j) • (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k))
    · exact hf_eq
    · rw [← Finset.sum_attach f.1.coeff.support]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_sum, ← Finset.sum_attach (f.1.coeff k.1).support]
      rfl
  conv_lhs => rw [hf_eq, map_sum, ← Finset.sum_attach f.1.coeff.support]
  conv_rhs => rw [hf_gl, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, map_sum, ← Finset.sum_attach (f.1.coeff k.1).support]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, map_smul]
  rw [hmonom k.1 j.1 (hdeg_mem k.1 k.2 j.1 j.2) (hmem k.1 k.2 j.1 j.2)]

private theorem laurent_gl_mul {R : Type u} [CommRing R] (degZ degA : ℤ)
    {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)}
    (hx : ∀ (k : ℤ) (j : ℕ), (x.coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = u)
    (hy : ∀ (k : ℤ) (j : ℕ), (y.coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = v) :
    ∀ (k : ℤ) (j : ℕ), ((x * y).coeff k).coeff j ≠ 0 → (j : ℤ) * degZ + k * degA = u + v := by
  intro k j hne
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
  change (Polynomial.lcoeff R j) (∑ m₁ ∈ x.coeff.support,
    y.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then x.coeff m₁ * r₂ else 0) ≠ 0 at hne
  rw [map_sum] at hne
  obtain ⟨k1, hk1, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.sum, map_sum] at hne1
  obtain ⟨k2, hk2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  change (if k1 + k2 = k then x.coeff k1 * y.coeff k2 else 0).coeff j ≠ 0 at hne2
  split_ifs at hne2 with hk12
  · rw [Polynomial.coeff_mul] at hne2
    obtain ⟨⟨j1, j2⟩, hj12, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
    have hj1 : (x.coeff k1).coeff j1 ≠ 0 := left_ne_zero_of_mul hne3
    have hj2 : (y.coeff k2).coeff j2 ≠ 0 := right_ne_zero_of_mul hne3
    have hd1 := hx k1 j1 hj1
    have hd2 := hy k2 j2 hj2
    have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hj12
    rw [← hk12, ← hj_eq]
    push_cast
    linarith
  · exact absurd rfl hne2

private theorem laurent_compat_monoid_axioms {R : Type u} [CommRing R]
    (GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)))
    (KL : ∀ w : ℤ, ℕ → Submodule R (GL w)) :
    letI : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
    ∀ (Compat : ∀ w : ℤ, Submodule R (∀ n : ℕ, (GL w) ⧸ (KL w n)))
    (hone : (1 : LaurentPolynomial (Polynomial R)) ∈ GL 0)
    (hmul : ∀ {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → x * y ∈ GL (u + v))
    (_ : ∀ (w : ℤ) (s : Compat w) (m1 m2 : ℕ),
      ∃ a : GL w, s.1 m1 = Submodule.Quotient.mk a ∧ s.1 m2 = Submodule.Quotient.mk a)
    (mulAt : ∀ (u v : ℤ) (n : ℕ),
      ((GL u) ⧸ (KL u (n + v.toNat))) → ((GL v) ⧸ (KL v (n + u.toNat))) →
      ((GL (u + v)) ⧸ (KL (u + v) n)))
    (_ : ∀ (u v : ℤ) (n : ℕ) (a : GL u) (b : GL v),
      mulAt u v n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * b, hmul a.2 b.2⟩)
    (mulCompat : ∀ (u v : ℤ), Compat u → Compat v → Compat (u + v))
    (_ : ∀ (u v : ℤ) (x : Compat u) (y : Compat v) (n : ℕ),
      (mulCompat u v x y).1 n = mulAt u v n (x.1 (n + v.toNat)) (y.1 (n + u.toNat)))
    (oneCompat : Compat 0)
    (_ : ∀ n : ℕ, oneCompat.1 n = Submodule.Quotient.mk ⟨1, hone⟩),
    letI : ∀ w : ℤ, AddCommGroup ↥(Compat w) := fun w => (Compat w).addCommGroup
    letI : GradedMonoid.GOne (fun w => ↥(Compat w)) := ⟨oneCompat⟩
    letI : GradedMonoid.GMul (fun w => ↥(Compat w)) := ⟨fun {u v} x y => mulCompat u v x y⟩
    (∀ a : GradedMonoid (fun w => ↥(Compat w)), 1 * a = a) ∧
    (∀ a : GradedMonoid (fun w => ↥(Compat w)), a * 1 = a) ∧
    (∀ a b c : GradedMonoid (fun w => ↥(Compat w)), (a * b) * c = a * (b * c)) ∧
    (∀ a b : GradedMonoid (fun w => ↥(Compat w)), a * b = b * a) := by
  let : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
  intro Compat hone hmul exists_rep2 mulAt hmulAt_mk mulCompat hmulCompat_val
    oneCompat honeCompat_val
  let : ∀ w : ℤ, AddCommGroup ↥(Compat w) := fun w => (Compat w).addCommGroup
  have sigma_ext : ∀ {F : ℤ → Type u} {i j : ℤ} {x : F i} {y : F j}
      (h : i = j), cast (congrArg F h) x = y → (⟨i, x⟩ : GradedMonoid F) = ⟨j, y⟩ := by
    intro F i j x y h hxy; subst h; subst hxy; rfl
  have hcast_compat : ∀ {i j : ℤ} (h : i = j) (x : Compat i) (n : ℕ) (a : GL i),
      x.1 n = Submodule.Quotient.mk a →
      (cast (congrArg (fun w => ↥(Compat w)) h) x).1 n =
        Submodule.Quotient.mk (cast (congrArg (fun w => ↥(GL w)) h) a) := by
    intro i j h x n a ha; subst h; exact ha
  have hcast_gl : ∀ {i j : ℤ} (h : i = j) (t : GL i),
      ((cast (congrArg (fun d => ↥(GL d)) h) t : GL j) : LaurentPolynomial (Polynomial R)) = t := by
    intro i j h t; subst h; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨u, x⟩
    apply sigma_ext (zero_add u)
    apply Subtype.ext; funext n
    obtain ⟨a, ha1, ha2⟩ := exists_rep2 u x (n + (0 : ℤ).toNat) n
    change (cast (congrArg (fun w => ↥(Compat w)) (zero_add u)) (mulCompat 0 u oneCompat x)).1 n = x.1 n
    have hl : (mulCompat 0 u oneCompat x).1 n = Submodule.Quotient.mk ⟨(1 : LaurentPolynomial (Polynomial R)) * a, hmul hone a.2⟩ := by
      rw [hmulCompat_val, honeCompat_val, ha1, hmulAt_mk]
    rw [hcast_compat (zero_add u) _ n _ hl, ha2]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (zero_add u) _).trans (one_mul _)
  · rintro ⟨u, x⟩
    apply sigma_ext (add_zero u)
    apply Subtype.ext; funext n
    obtain ⟨a, ha1, ha2⟩ := exists_rep2 u x (n + (0 : ℤ).toNat) n
    change (cast (congrArg (fun w => ↥(Compat w)) (add_zero u)) (mulCompat u 0 x oneCompat)).1 n = x.1 n
    have hl : (mulCompat u 0 x oneCompat).1 n = Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * 1, hmul a.2 hone⟩ := by
      rw [hmulCompat_val, honeCompat_val, ha1, hmulAt_mk]
    rw [hcast_compat (add_zero u) _ n _ hl, ha2]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (add_zero u) _).trans (mul_one _)
  · rintro ⟨u, x⟩ ⟨v, y⟩ ⟨w, z⟩
    apply sigma_ext (add_assoc u v w)
    apply Subtype.ext; funext n
    obtain ⟨a, ha1, ha2⟩ := exists_rep2 u x (n + w.toNat + v.toNat) (n + (v + w).toNat)
    obtain ⟨b, hb1, hb2⟩ := exists_rep2 v y (n + w.toNat + u.toNat) (n + u.toNat + w.toNat)
    obtain ⟨c, hc1, hc2⟩ := exists_rep2 w z (n + (u + v).toNat) (n + u.toNat + v.toNat)
    change (cast (congrArg (fun d => ↥(Compat d)) (add_assoc u v w))
      (mulCompat (u + v) w (mulCompat u v x y) z)).1 n =
      (mulCompat u (v + w) x (mulCompat v w y z)).1 n
    have hxy : (mulCompat u v x y).1 (n + w.toNat) =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * b, hmul a.2 b.2⟩ := by
      rw [hmulCompat_val, ha1, hb1, hmulAt_mk]
    have hyz : (mulCompat v w y z).1 (n + u.toNat) =
        Submodule.Quotient.mk ⟨(b : LaurentPolynomial (Polynomial R)) * c, hmul b.2 c.2⟩ := by
      rw [hmulCompat_val, hb2, hc2, hmulAt_mk]
    have hlhs : (mulCompat (u + v) w (mulCompat u v x y) z).1 n =
        Submodule.Quotient.mk ⟨((a : LaurentPolynomial (Polynomial R)) * b) * c, hmul (hmul a.2 b.2) c.2⟩ := by
      rw [hmulCompat_val, hxy, hc1, hmulAt_mk]
    have hrhs : (mulCompat u (v + w) x (mulCompat v w y z)).1 n =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * (b * c), hmul a.2 (hmul b.2 c.2)⟩ := by
      rw [hmulCompat_val, ha2, hyz, hmulAt_mk]
    rw [hcast_compat (add_assoc u v w) _ n _ hlhs, hrhs]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (add_assoc u v w) _).trans (mul_assoc _ _ _)
  · rintro ⟨u, x⟩ ⟨v, y⟩
    apply sigma_ext (add_comm u v)
    apply Subtype.ext; funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + v.toNat))
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 (n + u.toNat))
    change (cast (congrArg (fun d => ↥(Compat d)) (add_comm u v))
      (mulCompat u v x y)).1 n = (mulCompat v u y x).1 n
    have hlhs : (mulCompat u v x y).1 n =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * b, hmul a.2 b.2⟩ := by
      rw [hmulCompat_val, ← ha, ← hb, hmulAt_mk]
    have hrhs : (mulCompat v u y x).1 n =
        Submodule.Quotient.mk ⟨(b : LaurentPolynomial (Polynomial R)) * a, hmul b.2 a.2⟩ := by
      rw [hmulCompat_val, ← ha, ← hb, hmulAt_mk]
    rw [hcast_compat (add_comm u v) _ n _ hlhs, hrhs]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (add_comm u v) _).trans (mul_comm _ _)

/- Given an explicitly indexed family of graded submodules, quotient submodules at every
   level, and the stated common-representative compatibility condition, the induced operations
   satisfy the additive and scalar laws below. The family GL is the chosen grading data; this
   lemma does not assume particular weights for z and a. -/
private theorem laurent_compat_ring_axioms {R : Type u} [CommRing R]
    (GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)))
    (KL : ∀ w : ℤ, ℕ → Submodule R (GL w)) :
    letI : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
    ∀ (Compat : ∀ w : ℤ, Submodule R (∀ n : ℕ, (GL w) ⧸ (KL w n)))
    (halg_mem : ∀ r : R, algebraMap R (LaurentPolynomial (Polynomial R)) r ∈ GL 0)
    (hmul : ∀ {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → x * y ∈ GL (u + v))
    (_ : ∀ (w : ℤ) (s : Compat w) (m1 m2 : ℕ),
      ∃ a : GL w, s.1 m1 = Submodule.Quotient.mk a ∧ s.1 m2 = Submodule.Quotient.mk a)
    (mulAt : ∀ (u v : ℤ) (n : ℕ),
      ((GL u) ⧸ (KL u (n + v.toNat))) → ((GL v) ⧸ (KL v (n + u.toNat))) →
      ((GL (u + v)) ⧸ (KL (u + v) n)))
    (_ : ∀ (u v : ℤ) (n : ℕ) (a : GL u) (b : GL v),
      mulAt u v n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * b, hmul a.2 b.2⟩)
    (mulCompat : ∀ (u v : ℤ), Compat u → Compat v → Compat (u + v))
    (_ : ∀ (u v : ℤ) (x : Compat u) (y : Compat v) (n : ℕ),
      (mulCompat u v x y).1 n = mulAt u v n (x.1 (n + v.toNat)) (y.1 (n + u.toNat)))
    (scalarCompat : R →+ Compat 0)
    (_ : ∀ (r : R) (n : ℕ),
      (scalarCompat r).1 n = Submodule.Quotient.mk ⟨algebraMap R _ r, halg_mem r⟩),
    letI : ∀ w : ℤ, AddCommGroup ↥(Compat w) := fun w => (Compat w).addCommGroup
    letI : GradedMonoid.GMul (fun w => ↥(Compat w)) := ⟨fun {u v} x y => mulCompat u v x y⟩
    (∀ {u v : ℤ} (x : Compat u), mulCompat u v x 0 = 0) ∧
    (∀ {u v : ℤ} (y : Compat v), mulCompat u v 0 y = 0) ∧
    (∀ {u v : ℤ} (x : Compat u) (y z : Compat v),
      mulCompat u v x (y + z) = mulCompat u v x y + mulCompat u v x z) ∧
    (∀ {u v : ℤ} (x y : Compat u) (z : Compat v),
      mulCompat u v (x + y) z = mulCompat u v x z + mulCompat u v y z) ∧
    (∀ (r : R) (x : GradedMonoid (fun w => ↥(Compat w))),
      GradedMonoid.mk (A := fun w => ↥(Compat w)) 0 (scalarCompat r) * x =
        x * GradedMonoid.mk (A := fun w => ↥(Compat w)) 0 (scalarCompat r)) ∧
    (∀ (r : R) (x : GradedMonoid (fun w => ↥(Compat w))),
      GradedMonoid.mk (A := fun w => ↥(Compat w)) x.fst (r • x.snd) =
        GradedMonoid.mk (A := fun w => ↥(Compat w)) 0 (scalarCompat r) * x) := by
  let : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
  intro Compat halg_mem hmul exists_rep2 mulAt hmulAt_mk mulCompat hmulCompat_val
    scalarCompat hscalarCompat_val
  let : ∀ w : ℤ, AddCommGroup ↥(Compat w) := fun w => (Compat w).addCommGroup
  have sigma_ext : ∀ {F : ℤ → Type u} {i j : ℤ} {x : F i} {y : F j}
      (h : i = j), cast (congrArg F h) x = y → (⟨i, x⟩ : GradedMonoid F) = ⟨j, y⟩ := by
    intro F i j x y h hxy; subst h; subst hxy; rfl
  have hcast_compat : ∀ {i j : ℤ} (h : i = j) (x : Compat i) (n : ℕ) (a : GL i),
      x.1 n = Submodule.Quotient.mk a →
      (cast (congrArg (fun w => ↥(Compat w)) h) x).1 n =
        Submodule.Quotient.mk (cast (congrArg (fun w => ↥(GL w)) h) a) := by
    intro i j h x n a ha; subst h; exact ha
  have hcast_gl : ∀ {i j : ℤ} (h : i = j) (t : GL i),
      ((cast (congrArg (fun d => ↥(GL d)) h) t : GL j) : LaurentPolynomial (Polynomial R)) = t := by
    intro i j h t; subst h; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v x
    apply Subtype.ext; funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + v.toNat))
    rw [hmulCompat_val, ← ha]
    change mulAt u v n (Submodule.Quotient.mk a) (Submodule.Quotient.mk 0) = Submodule.Quotient.mk 0
    rw [hmulAt_mk]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact mul_zero _
  · intro u v y
    apply Subtype.ext; funext n
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 (n + u.toNat))
    rw [hmulCompat_val, ← hb]
    change mulAt u v n (Submodule.Quotient.mk 0) (Submodule.Quotient.mk b) = Submodule.Quotient.mk 0
    rw [hmulAt_mk]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact zero_mul _
  · intro u v x y z
    apply Subtype.ext; funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + v.toNat))
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 (n + u.toNat))
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 (n + u.toNat))
    change (mulCompat u v x (y + z)).1 n = (mulCompat u v x y).1 n + (mulCompat u v x z).1 n
    rw [hmulCompat_val, hmulCompat_val, hmulCompat_val]
    change mulAt u v n (x.1 _) (y.1 _ + z.1 _) = _
    rw [← ha, ← hb, ← hc, ← Submodule.Quotient.mk_add, hmulAt_mk, hmulAt_mk, hmulAt_mk,
      ← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact mul_add _ _ _
  · intro u v x y z
    apply Subtype.ext; funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + v.toNat))
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 (n + v.toNat))
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 (n + u.toNat))
    change (mulCompat u v (x + y) z).1 n = (mulCompat u v x z).1 n + (mulCompat u v y z).1 n
    rw [hmulCompat_val, hmulCompat_val, hmulCompat_val]
    change mulAt u v n (x.1 _ + y.1 _) (z.1 _) = _
    rw [← ha, ← hb, ← hc, ← Submodule.Quotient.mk_add, hmulAt_mk, hmulAt_mk, hmulAt_mk,
      ← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact add_mul _ _ _
  · intro r ⟨u, x⟩
    apply sigma_ext (by omega : 0 + u = u + 0)
    apply Subtype.ext; funext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.1 (n + (0 : ℤ).toNat))
    have hlhs : (mulCompat 0 u (scalarCompat r) x).1 n =
        Submodule.Quotient.mk ⟨algebraMap R _ r * a, hmul (halg_mem r) a.2⟩ := by
      rw [hmulCompat_val, hscalarCompat_val, ← ha, hmulAt_mk]
    have hrhs : (mulCompat u 0 x (scalarCompat r)).1 n =
        Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * algebraMap R _ r,
          hmul a.2 (halg_mem r)⟩ := by
      rw [hmulCompat_val, hscalarCompat_val, ← ha, hmulAt_mk]
    change (cast (congrArg (fun d => ↥(Compat d)) (by omega : 0 + u = u + 0))
      (mulCompat 0 u (scalarCompat r) x)).1 n = (mulCompat u 0 x (scalarCompat r)).1 n
    rw [hcast_compat (by omega : 0 + u = u + 0) _ n _ hlhs, hrhs]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (by omega : 0 + u = u + 0) _).trans (mul_comm _ _)
  · intro r ⟨u, x⟩
    apply sigma_ext (zero_add u).symm
    apply Subtype.ext; funext n
    obtain ⟨a, ha1, ha2⟩ := exists_rep2 u x (n + (0 : ℤ).toNat) n
    have hlhs : (r • x).1 n = Submodule.Quotient.mk (r • a) := by
      change r • x.1 n = _; rw [ha2]; rfl
    have hrhs : (mulCompat 0 u (scalarCompat r) x).1 n =
        Submodule.Quotient.mk ⟨algebraMap R _ r * a, hmul (halg_mem r) a.2⟩ := by
      rw [hmulCompat_val, hscalarCompat_val, ha1, hmulAt_mk]
    change (cast (congrArg (fun d => ↥(Compat d)) (zero_add u).symm) (r • x)).1 n =
      (mulCompat 0 u (scalarCompat r) x).1 n
    rw [hcast_compat (zero_add u).symm _ n _ hlhs, hrhs]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext
    exact (hcast_gl (zero_add u).symm _).trans (Algebra.smul_def r (a : LaurentPolynomial (Polynomial R)))

private theorem laurent_exists_rep2 {R : Type u} [CommRing R]
    (GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)))
    (KL : ∀ w : ℤ, ℕ → Submodule R (GL w)) :
    letI : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
    ∀ (transL : ∀ (w : ℤ) (m n : ℕ), n ≤ m → ((GL w) ⧸ (KL w m)) →ₗ[R] ((GL w) ⧸ (KL w n)))
      (_ : ∀ w m n hnm (a : GL w), transL w m n hnm (Submodule.Quotient.mk a) = Submodule.Quotient.mk a)
      (Compat : ∀ w : ℤ, Submodule R (∀ n : ℕ, (GL w) ⧸ (KL w n)))
      (_ : ∀ w (s : Compat w) n, transL w (n + 1) n (Nat.le_succ n) (s.1 (n + 1)) = s.1 n),
      ∀ (w : ℤ) (s : Compat w) (m1 m2 : ℕ),
        ∃ a : GL w, s.1 m1 = Submodule.Quotient.mk a ∧ s.1 m2 = Submodule.Quotient.mk a := by
  let : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
  intro transL htrans_mk Compat hcompat w s m1 m2
  have htrans_compat : ∀ (m n : ℕ) (hnm : n ≤ m), transL w m n hnm (s.1 m) = s.1 n := by
    intro m n hnm
    induction m, hnm using Nat.le_induction with
    | base =>
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (s.1 n)
      rw [← ha, htrans_mk]
    | succ k hk ih =>
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (s.1 (k + 1))
      have hk_eq : s.1 k = Submodule.Quotient.mk a := by
        rw [← hcompat w s k, ← ha, htrans_mk]
      rw [← ha, htrans_mk, ← ih, hk_eq, htrans_mk]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (s.1 (max m1 m2))
  refine ⟨a, ?_, ?_⟩
  · rw [← htrans_compat (max m1 m2) m1 (le_max_left _ _), ← ha, htrans_mk]
  · rw [← htrans_compat (max m1 m2) m2 (le_max_right _ _), ← ha, htrans_mk]

private theorem laurent_gl_zpow {R : Type u} [CommRing R] (degZ degA : ℤ) (j : ℕ) :
    ∀ (k : ℤ) (j' : ℕ),
      (((LaurentPolynomial.C (Polynomial.X ^ j : Polynomial R)).coeff k).coeff j') ≠ 0 →
      (j' : ℤ) * degZ + k * degA = (j : ℤ) * degZ := by
  induction j with
  | zero => simpa using laurent_gl_one (R := R) degZ degA
  | succ j ih =>
    have hdeg : ((j + 1 : ℕ) : ℤ) * degZ = (j : ℤ) * degZ + degZ := by push_cast; ring
    rw [hdeg, pow_succ, map_mul]
    exact laurent_gl_mul degZ degA ih (laurent_gl_z degZ degA)

private theorem laurent_ι_zpow_monom {R : Type u} [CommRing R] {K0 : Type u} [CommRing K0] [Algebra R K0]
    (degZ degA : ℤ)
    (GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)))
    (hone : (1 : LaurentPolynomial (Polynomial R)) ∈ GL 0)
    (hmul : ∀ {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → x * y ∈ GL (u + v))
    (hz_mem : (LaurentPolynomial.C (Polynomial.X : Polynomial R)) ∈ GL degZ)
    (ha_mem : ∀ k : ℤ, (LaurentPolynomial.T k : LaurentPolynomial (Polynomial R)) ∈ GL (k * degA))
    (hz_pow_mem : ∀ j : ℕ, (LaurentPolynomial.C (Polynomial.X ^ j : Polynomial R)) ∈ GL ((j : ℤ) * degZ))
    (toK0Deg : ∀ w : ℤ, GL w → K0)
    (htoK0Deg_eq : ∀ {u v : ℤ}, u = v → ∀ (f : GL u) (g : GL v),
      (f : LaurentPolynomial (Polynomial R)) = g → toK0Deg u f = toK0Deg v g)
    (htoK0Deg_mul : ∀ {u v : ℤ} (f : GL u) (g : GL v),
      toK0Deg u f * toK0Deg v g = toK0Deg (u + v) ⟨(f : LaurentPolynomial (Polynomial R)) * g, hmul f.2 g.2⟩)
    (htoK0Deg_one : toK0Deg 0 ⟨1, hone⟩ = 1)
    (polyToK0 : Polynomial R →ₐ[R] K0)
    (hpoly_X : polyToK0 Polynomial.X = toK0Deg degZ ⟨LaurentPolynomial.C Polynomial.X, hz_mem⟩)
    (tK0 : Multiplicative ℤ →* K0)
    (htK0_apply : ∀ k : ℤ, tK0 (Multiplicative.ofAdd k) = toK0Deg (k * degA) ⟨LaurentPolynomial.T k, ha_mem k⟩)
    (ι : LaurentPolynomial (Polynomial R) →ₐ[R] K0)
    (hι_single : ∀ (p : Polynomial R) (k : ℤ),
      ι (AddMonoidAlgebra.single k p) = polyToK0 p * tK0 (Multiplicative.ofAdd k)) :
    ∀ (k : ℤ) (j : ℕ) (w : ℤ) (hw : (j : ℤ) * degZ + k * degA = w),
      ι (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) =
        toK0Deg w ⟨LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k,
          hw ▸ hmul (hz_pow_mem j) (ha_mem k)⟩ := by
  have hι_zpow : ∀ j : ℕ, polyToK0 (Polynomial.X ^ j) =
      toK0Deg ((j : ℤ) * degZ) ⟨LaurentPolynomial.C (Polynomial.X ^ j), hz_pow_mem j⟩ := by
    intro j
    induction j with
    | zero =>
      conv_lhs => rw [pow_zero, map_one, ← htoK0Deg_one]
      exact htoK0Deg_eq (by simp) _ _ (by simp)
    | succ j ih =>
      conv_lhs => rw [pow_succ, map_mul, ih]
      rw [hpoly_X, htoK0Deg_mul]
      exact htoK0Deg_eq (by push_cast; ring) _ _ (by
        change LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.C Polynomial.X =
          LaurentPolynomial.C (Polynomial.X ^ (j + 1))
        rw [pow_succ, map_mul])
  intro k j w hw
  have h1 : ι (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) =
      polyToK0 (Polynomial.X ^ j) * tK0 (Multiplicative.ofAdd k) := by
    change ι (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.X ^ j) *
        AddMonoidAlgebra.single k (1 : Polynomial R)) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    exact hι_single (Polynomial.X ^ j) k
  rw [h1, hι_zpow j, htK0_apply k, htoK0Deg_mul]
  subst hw
  rfl

/-- The compatibility laws and projections for a fixed presentation of the
graded Laurent completion. -/
@[blueprint "laurent_completion_presentation"]
abbrev LaurentCompletionPresentation
    (R : Type u) [CommRing R] (degZ degA : ℤ)
    (K0 : Type u) [CommRing K0] [Algebra R K0] (G : ℤ → Submodule R K0) : Type u :=
    let GL : ℤ → Submodule R (LaurentPolynomial (Polynomial R)) := fun w =>
      { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
          (j : ℤ) * degZ + k * degA = w}
        add_mem' := fun {f g} hf hg k j hne => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
          by_cases h1 : (f.coeff k).coeff j = 0
          · rw [h1, zero_add] at hne; exact hg k j hne
          · exact hf k j h1
        zero_mem' := fun k j hne => by simp at hne
        smul_mem' := fun r {f} hf k j hne => by
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
            AddMonoidAlgebra.coeff_smul_apply] at hne
          exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }
    let IL : ℕ → Submodule R (LaurentPolynomial (Polynomial R)) := fun n =>
      { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
        add_mem' := fun {f g} hf hg k hk => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
        zero_mem' := fun k _ => by simp
        smul_mem' := fun r {f} hf k hk => by
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }
    let hIL : Antitone IL := fun _ _ hnm _ hx k hk =>
      hx k (lt_of_lt_of_le hk (Nat.cast_le.mpr hnm))
    let KL : ∀ w : ℤ, ℕ → Submodule R (GL w) := fun w n => (IL n).comap (GL w).subtype
    letI : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
    let hKL (w : ℤ) : Antitone (KL w) := fun _ _ hnm => Submodule.comap_mono (hIL hnm)
    let tower (w : ℤ) := TauCeti.ModuleTower.quotients (KL w) (hKL w)
    let Compat (w : ℤ) := (tower w).lim
    let classAt (w : ℤ) := TauCeti.ModuleTower.quotientsπ (KL w) (hKL w)
    let toCompat (w : ℤ) := TauCeti.ModuleTower.toLimQuotients (KL w) (hKL w)
    { p : (∀ w : ℤ, ↥(Compat w) ≃ₗ[R] ↥(G w)) × ((LaurentPolynomial (Polynomial R) →ₐ[R] K0) × (ℕ → ℤ → K0 →ₗ[R] R)) //
      DirectSum.IsInternal G ∧
      ((1 : K0) ∈ G 0) ∧
      (∀ r : R, algebraMap R K0 r ∈ G 0) ∧
      (∀ u v (x : G u) (y : G v), (x : K0) * (y : K0) ∈ G (u + v)) ∧
      (∀ (w : ℤ) (f : GL w),
        p.2.1 (f : LaurentPolynomial (Polynomial R)) =
          (p.1 w (toCompat w f) : K0)) ∧
      (∀ (u v : ℤ) (x : Compat u) (y : Compat v) (n m₁ m₂ : ℕ)
          (a : GL u) (b : GL v)
          (hab : (a : LaurentPolynomial (Polynomial R)) * b ∈ GL (u + v))
          (hxy : (p.1 u x : K0) * (p.1 v y : K0) ∈ G (u + v)),
        (∀ k : ℤ, k < -(m₁ : ℤ) → (a : LaurentPolynomial (Polynomial R)).coeff k = 0) →
        (∀ k : ℤ, k < -(m₂ : ℤ) → (b : LaurentPolynomial (Polynomial R)).coeff k = 0) →
        x.1 (n + m₂) = classAt u (n + m₂) a →
        y.1 (n + m₁) = classAt v (n + m₁) b →
        ((p.1 (u + v)).symm ⟨(p.1 u x : K0) * (p.1 v y : K0), hxy⟩).1 n =
          classAt (u + v) n ⟨(a : LaurentPolynomial (Polynomial R)) * b, hab⟩) ∧
      (∀ (j : ℕ) (k : ℤ) (x : Compat ((j : ℤ) * degZ + k * degA))
          (f : GL ((j : ℤ) * degZ + k * degA)),
        x.1 (k.toNat + 1) = classAt _ (k.toNat + 1) f →
        p.2.2 j k (p.1 _ x : K0) = (f.1.coeff k).coeff j) ∧
      (∀ (j : ℕ) (k w : ℤ) (x : Compat w), w ≠ (j : ℤ) * degZ + k * degA →
        p.2.2 j k (p.1 w x : K0) = 0) ∧
      Nonempty (K0 ≃ₗ[R] ↥(HodgeAtoms.NativeFilteredGradedModuleCompletion.completion GL IL hIL)) }

/-- A graded Laurent completion with its scalar coefficient projections and
the polynomial and truncation compatibility laws. -/
@[blueprint "graded_laurent_completion_data"]
abbrev LaurentGradedCompletionData (R : Type u) [CommRing R] (degZ degA : ℤ) : Type (u + 1) :=
  Σ (K0 : Type u) (_ : CommRing K0) (_ : Algebra R K0) (G : ℤ → Submodule R K0),
    LaurentCompletionPresentation R degZ degA K0 G

private theorem laurentGradedCompletion_nonempty
    (R : Type u) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0) :
    Nonempty (LaurentGradedCompletionData R degZ degA) := by
  unfold LaurentGradedCompletionData LaurentCompletionPresentation
  extract_lets GL IL hIL KL hKL tower Compat classAt toCompat
  let : ∀ w : ℤ, AddCommGroup ↥(GL w) := fun w => (GL w).addCommGroup
  -- Step 1: basic properties of GL and IL
  have hone : (1 : LaurentPolynomial (Polynomial R)) ∈ GL 0 :=
    laurent_gl_one degZ degA
  have halg_mem : ∀ r : R, algebraMap R (LaurentPolynomial (Polynomial R)) r ∈ GL 0 := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact (GL 0).smul_mem r hone
  have hmul : ∀ {u v : ℤ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → x * y ∈ GL (u + v) :=
    fun hx hy => laurent_gl_mul degZ degA hx hy
  have hmul_IL_left : ∀ {u v : ℤ} {n : ℕ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → x ∈ IL (n + v.toNat) → x * y ∈ IL n :=
    fun _ hy hxI => laurent_il_mul_left degZ hdegZ degA hdegA _ _ _ _ hy hxI
  have hmul_IL_right : ∀ {u v : ℤ} {n : ℕ} {x y : LaurentPolynomial (Polynomial R)},
      x ∈ GL u → y ∈ GL v → y ∈ IL (n + u.toNat) → x * y ∈ IL n := by
    intro u v n x y hx hy hyI
    rw [mul_comm]
    exact hmul_IL_left hy hx hyI
  -- Two coordinates have a common representative from the larger precision.
  have exists_rep2 : ∀ (w : ℤ) (s : Compat w) (m1 m2 : ℕ),
      ∃ a : GL w, s.1 m1 = Submodule.Quotient.mk a ∧ s.1 m2 = Submodule.Quotient.mk a := by
    intro w s m1 m2
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KL w) (hKL w)
      (max m1 m2) ((tower w).limπ (max m1 m2) s)
    refine ⟨a, ?_, ?_⟩
    · simpa only [TauCeti.ModuleTower.limπ_apply] using!
        (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left m1 m2) ha).symm
    · simpa only [TauCeti.ModuleTower.limπ_apply] using!
        (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_right m1 m2) ha).symm
  -- Step 3: graded multiplication on Compat
  let mulAt (u v : ℤ) (n : ℕ) :
      ((GL u) ⧸ (KL u (n + v.toNat))) → ((GL v) ⧸ (KL v (n + u.toNat))) →
      ((GL (u + v)) ⧸ (KL (u + v) n)) :=
    fun x y => Quotient.liftOn₂ x y
      (fun a b => Submodule.Quotient.mk ⟨(a : LaurentPolynomial (Polynomial R)) * b, hmul a.2 b.2⟩)
      (by
        intro a b a' b' ha hb
        have haI : ((a : LaurentPolynomial (Polynomial R)) - a') ∈ IL (n + v.toNat) :=
          (KL u (n + v.toNat)).quotientRel_def.mp ha
        have hbI : ((b : LaurentPolynomial (Polynomial R)) - b') ∈ IL (n + u.toNat) :=
          (KL v (n + u.toNat)).quotientRel_def.mp hb
        apply Quotient.sound
        apply (KL (u + v) n).quotientRel_def.mpr
        change ((a : LaurentPolynomial (Polynomial R)) * b - (a' : LaurentPolynomial (Polynomial R)) * b') ∈ IL n
        have hfac : (a : LaurentPolynomial (Polynomial R)) * b - a' * b' =
            ((a : LaurentPolynomial (Polynomial R)) - a') * b +
              a' * ((b : LaurentPolynomial (Polynomial R)) - b') := by ring
        rw [hfac]
        exact (IL n).add_mem
          (hmul_IL_left ((GL u).sub_mem a.2 a'.2) b.2 haI)
          (hmul_IL_right a'.2 ((GL v).sub_mem b.2 b'.2) hbI))
  let mulCompat (u v : ℤ) (x : Compat u) (y : Compat v) : Compat (u + v) :=
    ⟨fun n => mulAt u v n (x.1 (n + v.toNat)) (y.1 (n + u.toNat)),
      (tower (u + v)).mem_lim.mpr fun n => by
      show (tower (u + v)).transition n
        (mulAt u v (n + 1) (x.1 (n + 1 + v.toNat)) (y.1 (n + 1 + u.toNat))) =
        mulAt u v n (x.1 (n + v.toNat)) (y.1 (n + u.toNat))
      obtain ⟨a, ha1, ha2⟩ := exists_rep2 u x (n + 1 + v.toNat) (n + v.toNat)
      obtain ⟨b, hb1, hb2⟩ := exists_rep2 v y (n + 1 + u.toNat) (n + u.toNat)
      rw [ha1, hb1, ha2, hb2]
      exact TauCeti.ModuleTower.transition_quotientsπ (KL (u + v)) (hKL (u + v)) n _⟩
  have toCompat_coord (w : ℤ) (f : GL w) (n : ℕ) :
      (toCompat w f).1 n = Submodule.Quotient.mk f :=
    TauCeti.ModuleTower.coe_toLimQuotients_apply (KL w) (hKL w) f n
  let oneCompat : Compat 0 := toCompat 0 ⟨1, hone⟩
  let scalarCompat : R →+ Compat 0 :=
    (toCompat 0).toAddMonoidHom.comp
      { toFun := fun r => ⟨algebraMap R _ r, halg_mem r⟩
        map_zero' := Subtype.ext (map_zero (algebraMap R _))
        map_add' := fun r s => Subtype.ext (map_add (algebraMap R _) r s) }
  have hscalar_one : scalarCompat 1 = oneCompat := by
    change toCompat 0 ⟨algebraMap R _ 1, halg_mem 1⟩ = toCompat 0 ⟨1, hone⟩
    exact congrArg (toCompat 0) (Subtype.ext (map_one (algebraMap R _)))
  have hscalar_mul : ∀ r s : R, scalarCompat (r * s) = mulCompat 0 0 (scalarCompat r) (scalarCompat s) := by
    intro r s
    apply Subtype.ext; funext n
    change (toCompat 0 ⟨algebraMap R _ (r * s), halg_mem (r * s)⟩).1 n =
      mulAt 0 0 n ((toCompat 0 ⟨algebraMap R _ r, halg_mem r⟩).1 (n + 0))
        ((toCompat 0 ⟨algebraMap R _ s, halg_mem s⟩).1 (n + 0))
    simp only [toCompat_coord]
    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; exact map_mul _ r s
  let : ∀ w : ℤ, AddCommGroup ↥(Compat w) := fun w => (Compat w).addCommGroup
  let gOne : GradedMonoid.GOne (fun w => ↥(Compat w)) := ⟨oneCompat⟩
  let gMul : GradedMonoid.GMul (fun w => ↥(Compat w)) := ⟨fun {u v} x y => mulCompat u v x y⟩
  obtain ⟨hone_mul, hmul_one, hmul_assoc, hmul_comm⟩ :=
    laurent_compat_monoid_axioms GL KL Compat hone hmul exists_rep2
      mulAt (fun _ _ _ _ _ => rfl) mulCompat (fun _ _ _ _ _ => rfl)
      oneCompat (toCompat_coord 0 ⟨1, hone⟩)
  obtain ⟨hmul_zero, hzero_mul, hmul_add, hadd_mul, hcommutes, hsmul_def⟩ :=
    laurent_compat_ring_axioms GL KL Compat halg_mem hmul exists_rep2
      mulAt (fun _ _ _ _ _ => rfl) mulCompat (fun _ _ _ _ _ => rfl)
      scalarCompat (fun r => toCompat_coord 0 ⟨algebraMap R _ r, halg_mem r⟩)
  let gCommMon : GradedMonoid.GCommMonoid (fun w => ↥(Compat w)) :=
    { gOne, gMul with
      one_mul := hone_mul
      mul_one := hmul_one
      mul_assoc := hmul_assoc
      mul_comm := hmul_comm }
  let gCommRing : DirectSum.GCommRing (fun w => ↥(Compat w)) :=
    { gCommMon with
      natCast := fun k => scalarCompat (k : R)
      natCast_zero := by simp
      natCast_succ := fun k => by rw [Nat.cast_succ, map_add, hscalar_one]; rfl
      intCast := fun k => scalarCompat (k : R)
      intCast_ofNat := fun k => by simp
      intCast_negSucc_ofNat := fun k => by
        rw [Int.cast_negSucc, map_neg, Nat.cast_succ, map_add, hscalar_one]
      mul_zero := fun x => hmul_zero x
      zero_mul := fun y => hzero_mul y
      mul_add := fun x y z => hmul_add x y z
      add_mul := fun x y z => hadd_mul x y z }
  let gAlg : DirectSum.GAlgebra R (fun w => ↥(Compat w)) :=
    { toFun := scalarCompat
      map_one := hscalar_one
      map_mul := fun r s => congrArg (GradedMonoid.mk 0) (hscalar_mul r s)
      commutes := hcommutes
      smul_def := hsmul_def }
  -- Step 4: assemble K0, G, ofCompat, and ι
  let K0 : Type u := ⨁ w : ℤ, ↥(Compat w)
  let : CommRing K0 := inferInstance
  let : Algebra R K0 := inferInstance
  let G : ℤ → Submodule R K0 := fun w =>
    LinearMap.range (DirectSum.lof R ℤ (fun d => ↥(Compat d)) w)
  let ofCompat (w : ℤ) : ↥(Compat w) ≃ₗ[R] ↥(G w) :=
    LinearEquiv.ofInjective (DirectSum.lof R ℤ (fun d => ↥(Compat d)) w)
      (DirectSum.of_injective w)
  -- Canonical R-algebra homomorphism LPoly →ₐ[R] K0
  have hz_mem : (LaurentPolynomial.C (Polynomial.X : Polynomial R)) ∈ GL degZ :=
    laurent_gl_z degZ degA
  have ha_mem : ∀ k : ℤ, (LaurentPolynomial.T k : LaurentPolynomial (Polynomial R)) ∈ GL (k * degA) :=
    fun k => laurent_gl_a degZ degA k
  let toK0Deg (w : ℤ) (f : GL w) : K0 :=
    DirectSum.of (fun d => ↥(Compat d)) w (toCompat w f)
  have htoK0Deg_eq : ∀ {u v : ℤ} (h : u = v) (f : GL u) (g : GL v),
      (f : LaurentPolynomial (Polynomial R)) = g → toK0Deg u f = toK0Deg v g := by
    intro u v h f g hfg
    subst h
    congr 1
    exact Subtype.ext hfg
  have htoK0Deg_mul : ∀ {u v : ℤ} (f : GL u) (g : GL v),
      toK0Deg u f * toK0Deg v g = toK0Deg (u + v) ⟨(f : LaurentPolynomial (Polynomial R)) * g, hmul f.2 g.2⟩ := by
    intro u v f g
    change DirectSum.of (fun d => ↥(Compat d)) u _ * DirectSum.of (fun d => ↥(Compat d)) v _ = _
    rw [DirectSum.of_mul_of (A := fun d => ↥(Compat d))]
    congr 1
    apply Subtype.ext
    funext n
    change mulAt u v n ((toCompat u f).1 (n + v.toNat)) ((toCompat v g).1 (n + u.toNat)) =
      (toCompat (u + v) ⟨(f : LaurentPolynomial (Polynomial R)) * g, hmul f.2 g.2⟩).1 n
    simp only [toCompat_coord]
    rfl
  have htoK0Deg_add : ∀ {w : ℤ} (f g : GL w), toK0Deg w (f + g) = toK0Deg w f + toK0Deg w g := by
    intro w f g
    change DirectSum.of (fun d => ↥(Compat d)) w _ = DirectSum.of _ w _ + DirectSum.of _ w _
    rw [← map_add, map_add (toCompat w)]
  have htoK0Deg_smul : ∀ {w : ℤ} (r : R) (f : GL w), toK0Deg w (r • f) = r • toK0Deg w f := by
    intro w r f
    change DirectSum.of (fun d => ↥(Compat d)) w _ = r • DirectSum.of _ w _
    rw [← DirectSum.of_smul, map_smul (toCompat w)]
  let zK0 : K0 := toK0Deg degZ ⟨LaurentPolynomial.C Polynomial.X, hz_mem⟩
  let polyToK0 : Polynomial R →ₐ[R] K0 := Polynomial.aeval zK0
  let tK0 : Multiplicative ℤ →* K0 :=
    { toFun := fun k => toK0Deg (Multiplicative.toAdd k * degA)
        ⟨LaurentPolynomial.T (Multiplicative.toAdd k), ha_mem (Multiplicative.toAdd k)⟩
      map_one' := by
        change toK0Deg ((0 : ℤ) * degA) ⟨LaurentPolynomial.T 0, ha_mem 0⟩ = toK0Deg 0 ⟨1, hone⟩
        exact htoK0Deg_eq (zero_mul degA) _ _ LaurentPolynomial.T_zero
      map_mul' := fun k1 k2 => by
        change toK0Deg (Multiplicative.toAdd (k1 * k2) * degA) _ =
          toK0Deg (Multiplicative.toAdd k1 * degA) _ * toK0Deg (Multiplicative.toAdd k2 * degA) _
        rw [htoK0Deg_mul]
        exact htoK0Deg_eq (by rw [toAdd_mul, add_mul]) _ _ (by
          change LaurentPolynomial.T (Multiplicative.toAdd (k1 * k2)) =
            LaurentPolynomial.T (Multiplicative.toAdd k1) * LaurentPolynomial.T (Multiplicative.toAdd k2)
          rw [toAdd_mul, LaurentPolynomial.T_add]) }
  let ιRing : LaurentPolynomial (Polynomial R) →+* K0 :=
    AddMonoidAlgebra.liftNCRingHom polyToK0.toRingHom tK0 (fun _ _ => mul_comm _ _)
  let ι : LaurentPolynomial (Polynomial R) →ₐ[R] K0 :=
    { ιRing with
      commutes' := fun r => by
        change ιRing (AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C r)) = algebraMap R K0 r
        simp only [ιRing, AddMonoidAlgebra.liftNCRingHom_single, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, polyToK0, Polynomial.aeval_C]
        have h1 : tK0 (Multiplicative.ofAdd (0 : ℤ)) = 1 := tK0.map_one
        rw [h1, mul_one] }
  have hz_pow_mem : ∀ j : ℕ, (LaurentPolynomial.C (Polynomial.X ^ j : Polynomial R)) ∈ GL ((j : ℤ) * degZ) :=
    fun j => laurent_gl_zpow degZ degA j
  have hι_monom : ∀ (k : ℤ) (j : ℕ) (w : ℤ) (hw : (j : ℤ) * degZ + k * degA = w),
      ι (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) =
        toK0Deg w ⟨LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k,
          hw ▸ hmul (hz_pow_mem j) (ha_mem k)⟩ :=
    laurent_ι_zpow_monom degZ degA GL hone hmul hz_mem ha_mem hz_pow_mem toK0Deg
      htoK0Deg_eq htoK0Deg_mul rfl polyToK0 (Polynomial.aeval_X zK0) tK0 (fun _ => rfl) ι
      (fun p k => AddMonoidAlgebra.liftNCRingHom_single polyToK0.toRingHom tK0 (fun _ _ => mul_comm _ _) k p)
  have hι_deg : ∀ (w : ℤ) (f : GL w), ι (f : LaurentPolynomial (Polynomial R)) = toK0Deg w f := by
    let toK0Lin : ∀ w : ℤ, GL w →ₗ[R] K0 := fun w =>
      { toFun := toK0Deg w
        map_add' := fun a b => htoK0Deg_add a b
        map_smul' := fun r a => htoK0Deg_smul r a }
    intro w f
    exact laurent_ι_deg degZ degA GL (fun _ _ => Iff.rfl) ι w (toK0Lin w)
      (fun k j hdeg _ => hι_monom k j w hdeg) f
  have hG_int : DirectSum.IsInternal G := by
    have hG_eq : DirectSum.summand R (fun d => ↥(Compat d)) = G :=
      funext fun w => DirectSum.summand_def R (fun d => ↥(Compat d)) w
    rw [← hG_eq]
    exact DirectSum.isInternal_summand (R := R) (M := fun d => ↥(Compat d))
  let coeffPoly (k : ℤ) : LaurentPolynomial (Polynomial R) →ₗ[R] Polynomial R :=
    { toFun := fun f => f.coeff k
      map_add' := fun f g => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun r f => by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]; rfl }
  let coeffQ (j : ℕ) (k : ℤ) :
      let w : ℤ := (j : ℤ) * degZ + k * degA
      ((GL w) ⧸ (KL w (k.toNat + 1))) →ₗ[R] R := by
    intro w
    refine (KL w (k.toNat + 1)).liftQ
      ((Polynomial.lcoeff R j).comp ((coeffPoly k).comp (GL w).subtype)) ?_
    intro f hf
    change (f.1.coeff k).coeff j = 0
    have hkn : k < ((k.toNat + 1 : ℕ) : ℤ) := by omega
    rw [show f.1.coeff k = 0 from hf k hkn, Polynomial.coeff_zero]
  let coeff (j : ℕ) (k : ℤ) : K0 →ₗ[R] R :=
    let w : ℤ := (j : ℤ) * degZ + k * degA
    let read := (LinearMap.proj (R := R) (φ := fun n => (GL w) ⧸ (KL w n)) (k.toNat + 1))
    (coeffQ j k).comp (read.comp ((Compat w).subtype.comp
      (DirectSum.component R ℤ (fun u => ↥(Compat u)) w)))
  refine ⟨⟨K0, inferInstance, inferInstance, G,
    ⟨(ofCompat, ι, coeff), hG_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact ⟨oneCompat, rfl⟩
  · intro r; exact ⟨scalarCompat r, rfl⟩
  · intro u v x y
    rcases x.2 with ⟨cx, hcx⟩
    rcases y.2 with ⟨cy, hcy⟩
    refine ⟨mulCompat u v cx cy, ?_⟩
    have hcx' : (x : K0) = DirectSum.of (fun d => ↥(Compat d)) u cx := hcx.symm
    have hcy' : (y : K0) = DirectSum.of (fun d => ↥(Compat d)) v cy := hcy.symm
    change DirectSum.of (fun d => ↥(Compat d)) (u + v) (mulCompat u v cx cy) = (x : K0) * (y : K0)
    rw [hcx', hcy']
    exact (DirectSum.of_mul_of (A := fun d => ↥(Compat d)) cx cy).symm
  · intro w f
    exact hι_deg w f
  · intro u v x y n m₁ m₂ a b hab hxy ha_low hb_low ha hb
    have hmul_eq : (⟨(ofCompat u x : K0) * (ofCompat v y : K0), hxy⟩ : G (u + v)) =
        ofCompat (u + v) (mulCompat u v x y) := by
      apply Subtype.ext
      have hx_of : (ofCompat u x : K0) = DirectSum.of (fun d => ↥(Compat d)) u x := rfl
      have hy_of : (ofCompat v y : K0) = DirectSum.of (fun d => ↥(Compat d)) v y := rfl
      have hxy_of : (ofCompat (u + v) (mulCompat u v x y) : K0) =
          DirectSum.of (fun d => ↥(Compat d)) (u + v) (mulCompat u v x y) := rfl
      show (ofCompat u x : K0) * (ofCompat v y : K0) = (ofCompat (u + v) (mulCompat u v x y) : K0)
      rw [hx_of, hy_of, hxy_of]
      exact DirectSum.of_mul_of (A := fun d => ↥(Compat d)) x y
    rw [hmul_eq, LinearEquiv.symm_apply_apply]
    change mulAt u v n (x.1 (n + v.toNat)) (y.1 (n + u.toNat)) = _
    obtain ⟨a', ha'1, ha'2⟩ := exists_rep2 u x (n + v.toNat) (n + m₂)
    obtain ⟨b', hb'1, hb'2⟩ := exists_rep2 v y (n + u.toNat) (n + m₁)
    rw [ha'1, hb'1]
    have ha_diff : ((a' : LaurentPolynomial (Polynomial R)) - a) ∈ IL (n + m₂) :=
      (KL u (n + m₂)).quotientRel_def.mp (Quotient.exact (ha'2.symm.trans ha))
    have hb_diff : ((b' : LaurentPolynomial (Polynomial R)) - b) ∈ IL (n + m₁) :=
      (KL v (n + m₁)).quotientRel_def.mp (Quotient.exact (hb'2.symm.trans hb))
    have ha'_low : ∀ k : ℤ, k < -(m₁ : ℤ) → (a' : LaurentPolynomial (Polynomial R)).coeff k = 0 := by
      intro k hk
      have h0 : ((a' : LaurentPolynomial (Polynomial R)) - a).coeff k = 0 :=
        ha_diff k (by push_cast; omega)
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ha_low k hk, sub_zero] at h0
      exact h0
    have hmul_low : ∀ {m : ℕ} {f g : LaurentPolynomial (Polynomial R)},
        (∀ k : ℤ, k < ((n + m : ℕ) : ℤ) → f.coeff k = 0) →
        (∀ k : ℤ, k < -(m : ℤ) → g.coeff k = 0) →
        f * g ∈ IL n := by
      intro m f g hf hg k hk
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro k1 _
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro k2 hk2
      split_ifs with h12
      · have hk2_ge : -(m : ℤ) ≤ k2 := by
          by_contra hlt
          push Not at hlt
          exact Finsupp.mem_support_iff.mp hk2 (hg k2 hlt)
        rw [hf k1 (by push_cast; omega), zero_mul]
      · rfl
    apply Quotient.sound
    apply (KL (u + v) n).quotientRel_def.mpr
    change ((a' : LaurentPolynomial (Polynomial R)) * b' - (a : LaurentPolynomial (Polynomial R)) * b) ∈ IL n
    have hfac : (a' : LaurentPolynomial (Polynomial R)) * b' - a * b =
        ((a' : LaurentPolynomial (Polynomial R)) - a) * b +
          ((b' : LaurentPolynomial (Polynomial R)) - b) * a' := by ring
    rw [hfac]
    exact (IL n).add_mem (hmul_low ha_diff hb_low) (hmul_low hb_diff ha'_low)
  · intro j k x f h
    change coeffQ j k ((DirectSum.component R ℤ (fun u => ↥(Compat u)) _
      (DirectSum.lof R ℤ (fun u => ↥(Compat u)) _ x)).1 (k.toNat + 1)) = _
    rw [DirectSum.component.lof_self, h]
    rfl
  · intro j k w x hw
    change coeffQ j k ((DirectSum.component R ℤ (fun u => ↥(Compat u)) _
      (DirectSum.lof R ℤ (fun u => ↥(Compat u)) w x)).1 (k.toNat + 1)) = _
    rw [DirectSum.component.of, dite_eq_right hw]
    exact map_zero _
  · -- Degreewise canonical isomorphism with NativeFilteredGradedModuleCompletion.completion
    unfold HodgeAtoms.NativeFilteredGradedModuleCompletion.completion
    dsimp only
    have heq : ∀ w : ℤ, ↥(Compat w) ≃ₗ[R]
        ↥(CategoryTheory.Limits.limit (tower w)) := fun w =>
      (CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso
        (tower w).isLimitLimCone (CategoryTheory.Limits.limit.isLimit (tower w))).toLinearEquiv
    exact ⟨DirectSum.congrLinearEquiv (fun w => heq w)⟩

/-- For a commutative ring `R`, a positive integer `degZ`, and a negative integer `degA`,
this constructs the graded completion `R[z]((a))` of `LaurentPolynomial (Polynomial R)` with
respect to the descending chain `I_n = a^n R[z][a]` of homogeneous `R`-submodules, together with
its commutative `R`-algebra structure, its internal `ℤ`-grading, the linear equivalences
identifying its homogeneous pieces with the inverse limits of compatible sequences, and the
canonical `R`-algebra map `R[z][a, a⁻¹] → R[z]((a))`, together with scalar coefficient projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion"]
noncomputable def laurentGradedCompletion
    (R : Type u) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0) :
    LaurentGradedCompletionData R degZ degA :=
  Classical.choice (laurentGradedCompletion_nonempty R degZ hdegZ degA hdegA)

end HodgeAtoms.BlowupCoefficientRings
