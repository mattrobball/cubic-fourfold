module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.Polynomial.Div

public section

open Polynomial

namespace HodgeAtoms

/-- Affine chart calculation for the product centre: for an ideal `I` of `A` and
`K = I·A[v] + (v)`, membership in `K` and in `K²` is read from the constant and linear
coefficients, `K/K²` identifies `A`-linearly with `I/I² × A/I` by those coefficients, and
substitution `v ↦ a·v` acts as `(x, s) ↦ (x, a·s)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent"]
theorem productCenterAffineCotangent {A : Type*} [CommRing A] (I : Ideal A) :
    (∀ p : A[X], p ∈ Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} ↔ p.coeff 0 ∈ I) ∧
    (∀ p : A[X], p ∈ (Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X}) ^ 2 ↔
      p.coeff 0 ∈ I ^ 2 ∧ p.coeff 1 ∈ I) ∧
    ∃ e : Ideal.Cotangent (Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X}) ≃ₗ[A]
        (Ideal.Cotangent I × (A ⧸ I)),
      (∀ (p : A[X]) (hp : p ∈ Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X}),
        ∃ h0 : p.coeff 0 ∈ I,
          e (Ideal.toCotangent _ ⟨p, hp⟩) =
            (Ideal.toCotangent I ⟨p.coeff 0, h0⟩, Ideal.Quotient.mk I (p.coeff 1))) ∧
      (∀ (a : A) (q q' : ↥(Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X})),
        q'.1 = Polynomial.eval₂ (C : A →+* A[X]) (C a * X) q.1 →
        e (Ideal.toCotangent _ q') =
          ((e (Ideal.toCotangent _ q)).1, a • (e (Ideal.toCotangent _ q)).2)) := by
  set K : Ideal A[X] := Ideal.map (C : A →+* A[X]) I ⊔ Ideal.span {X} with hKdef
  have coeff0_mul : ∀ p q : A[X], (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
    intro p q
    simp [Polynomial.coeff_mul]
  have coeff1_mul : ∀ p q : A[X],
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    intro p q
    rw [Polynomial.coeff_mul]
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [h1]
    simp
  have memK : ∀ p : A[X], p ∈ K ↔ p.coeff 0 ∈ I := by
    intro p
    constructor
    · intro hp
      have hmem : Polynomial.evalRingHom (0 : A) p ∈
          Ideal.map (Polynomial.evalRingHom (0 : A)) K :=
        Ideal.mem_map_of_mem _ hp
      have hmap : Ideal.map (Polynomial.evalRingHom (0 : A)) K = I := by
        rw [hKdef, Ideal.map_sup, Ideal.map_map, Ideal.map_span]
        have hc : (Polynomial.evalRingHom (0 : A)).comp (C : A →+* A[X]) =
            RingHom.id A := by
          ext b
          simp
        rw [hc, Ideal.map_id]
        simp
      rw [hmap] at hmem
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hmem
    · intro hc0
      have hdvd : (X : A[X]) ∣ (p - C (p.coeff 0)) := by
        rw [Polynomial.X_dvd_iff]
        simp
      obtain ⟨q, hq⟩ := hdvd
      have hp_eq : p = C (p.coeff 0) + X * q :=
        (eq_add_of_sub_eq hq).trans (add_comm _ _)
      rw [hp_eq]
      have h1 : C (p.coeff 0) ∈ Ideal.map (C : A →+* A[X]) I :=
        Ideal.mem_map_of_mem _ hc0
      have h2 : (X : A[X]) * q ∈ Ideal.span {X} :=
        Ideal.mem_span_singleton'.mpr ⟨q, by rw [mul_comm]⟩
      exact Submodule.add_mem_sup h1 h2
  have memK2 : ∀ p : A[X], p ∈ K ^ 2 ↔ p.coeff 0 ∈ I ^ 2 ∧ p.coeff 1 ∈ I := by
    intro p
    let J : Ideal A[X] :=
      { carrier := {p | p.coeff 0 ∈ I ^ 2 ∧ p.coeff 1 ∈ I}
        add_mem' := by
          intro a b ha hb
          obtain ⟨ha1, ha2⟩ := ha
          obtain ⟨hb1, hb2⟩ := hb
          refine ⟨?_, ?_⟩ <;> simp only [coeff_add]
          · exact add_mem ha1 hb1
          · exact add_mem ha2 hb2
        zero_mem' := by simp
        smul_mem' := by
          intro r x hx
          simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
          rw [coeff0_mul, coeff1_mul]
          refine ⟨Ideal.mul_mem_left _ _ hx.1, ?_⟩
          refine add_mem (Ideal.mul_mem_left _ _ hx.2) ?_
          exact Ideal.mul_mem_left _ _ (Ideal.pow_le_self two_ne_zero hx.1) }
    have hJK : K * K ≤ J := by
      rw [Ideal.mul_le]
      intro r hr s hs
      have hr0 : r.coeff 0 ∈ I := (memK r).mp hr
      have hs0 : s.coeff 0 ∈ I := (memK s).mp hs
      show (r * s).coeff 0 ∈ I ^ 2 ∧ (r * s).coeff 1 ∈ I
      rw [coeff0_mul, coeff1_mul]
      refine ⟨(pow_two I).symm ▸ Ideal.mul_mem_mul hr0 hs0, ?_⟩
      exact add_mem (Ideal.mul_mem_right _ _ hr0) (Ideal.mul_mem_left _ _ hs0)
    constructor
    · intro hp
      rw [pow_two] at hp
      have hpJ := hJK hp
      exact hpJ
    · rintro ⟨h0, h1⟩
      have hdvd : (X : A[X]) ^ 2 ∣ (p - C (p.coeff 0) - C (p.coeff 1) * X) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        interval_cases d <;> simp
      obtain ⟨q, hq⟩ := hdvd
      have hp_eq : p = C (p.coeff 0) + C (p.coeff 1) * X + X ^ 2 * q := by
        rw [← hq]
        abel
      rw [hp_eq, pow_two]
      have hC0 : C (p.coeff 0) ∈ K * K := by
        have h1 : C (p.coeff 0) ∈ Ideal.map (C : A →+* A[X]) (I ^ 2) :=
          Ideal.mem_map_of_mem _ h0
        rw [Ideal.map_pow] at h1
        have hle : (Ideal.map (C : A →+* A[X]) I) ^ 2 ≤ K ^ 2 :=
          Ideal.pow_right_mono le_sup_left 2
        have h2 := hle h1
        rwa [pow_two] at h2
      have hC1 : C (p.coeff 1) * X ∈ K * K := by
        have h1 : C (p.coeff 1) ∈ K :=
          Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h1)
        have h2 : (X : A[X]) ∈ K :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self X)
        exact Ideal.mul_mem_mul h1 h2
      have hX2 : (X : A[X]) ^ 2 * q ∈ K * K := by
        have h2 : (X : A[X]) ∈ K :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self X)
        have hXq : (X : A[X]) * q ∈ K :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨q, by rw [mul_comm]⟩)
        have h := Ideal.mul_mem_mul h2 hXq
        have heq : (X : A[X]) * (X * q) = X ^ 2 * q := by ring
        rw [heq] at h
        exact h
      exact add_mem (add_mem hC0 hC1) hX2
  refine ⟨memK, memK2, ?_⟩
  -- The coefficient map `↥K →ₗ[A] I.Cotangent × (A ⧸ I)`.
  let g : K →ₗ[A] I :=
    { toFun := fun p => ⟨p.1.coeff 0, (memK p.1).mp p.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp [Algebra.smul_def, coeff0_mul] }
  let f1 : K →ₗ[A] I.Cotangent := I.toCotangent.comp g
  let f2 : K →ₗ[A] (A ⧸ I) :=
    I.mkQ.comp ((Polynomial.lcoeff A 1).comp (K.subtype.restrictScalars A))
  let f : K →ₗ[A] (I.Cotangent × (A ⧸ I)) := LinearMap.prod f1 f2
  have hf_apply : ∀ p : K, f p =
      (I.toCotangent ⟨p.1.coeff 0, (memK p.1).mp p.2⟩,
        Ideal.Quotient.mk I (p.1.coeff 1)) := by
    intro p
    rfl
  have hf_vanish : ∀ x y : K, f (x * y) = 0 := by
    intro x y
    rw [hf_apply]
    have hxy1 : (x * y : K).1 = x.1 * y.1 := rfl
    have hc0 : ((x * y : K).1).coeff 0 ∈ I ^ 2 := by
      rw [hxy1, coeff0_mul]
      exact (pow_two I).symm ▸ Ideal.mul_mem_mul ((memK x.1).mp x.2) ((memK y.1).mp y.2)
    have hc1 : ((x * y : K).1).coeff 1 ∈ I := by
      rw [hxy1, coeff1_mul]
      exact add_mem (Ideal.mul_mem_right _ _ ((memK x.1).mp x.2))
        (Ideal.mul_mem_left _ _ ((memK y.1).mp y.2))
    have h1 : I.toCotangent ⟨((x * y : K).1).coeff 0, (memK _).mp (x * y).2⟩ = 0 :=
      (I.toCotangent_eq_zero _).mpr hc0
    have h2 : Ideal.Quotient.mk I (((x * y : K).1).coeff 1) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hc1
    rw [h1, h2]
    rfl
  let Φ : K.Cotangent →ₗ[A] (I.Cotangent × (A ⧸ I)) := Ideal.Cotangent.lift f hf_vanish
  have hΦ : ∀ p : K, Φ (K.toCotangent p) =
      (I.toCotangent ⟨p.1.coeff 0, (memK p.1).mp p.2⟩,
        Ideal.Quotient.mk I (p.1.coeff 1)) := by
    intro p
    rw [Ideal.Cotangent.lift_toCotangent, hf_apply]
  have hbij : Function.Bijective Φ := by
    constructor
    · intro u v huv
      obtain ⟨p, rfl⟩ := K.toCotangent_surjective u
      obtain ⟨q, rfl⟩ := K.toCotangent_surjective v
      rw [hΦ, hΦ] at huv
      have hcomp := Prod.ext_iff.mp huv
      have hc0 : p.1.coeff 0 - q.1.coeff 0 ∈ I ^ 2 := by
        have h := (I.toCotangent_eq).mp hcomp.1
        exact h
      have hc1 : p.1.coeff 1 - q.1.coeff 1 ∈ I := by
        have h := (Ideal.Quotient.eq (I := I)).mp hcomp.2
        exact h
      apply (K.toCotangent_eq).mpr
      show p.1 - q.1 ∈ K ^ 2
      rw [memK2]
      constructor <;> simp only [coeff_sub] <;> assumption
    · rintro ⟨u, s⟩
      obtain ⟨f₀, rfl⟩ := I.toCotangent_surjective u
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective s
      have hmem : C f₀.1 + C b * X ∈ K := by
        apply (memK _).mpr
        have hc0 : (C f₀.1 + C b * X : A[X]).coeff 0 = f₀.1 := by
          simp [coeff0_mul]
        rw [hc0]
        exact f₀.2
      refine ⟨K.toCotangent ⟨C f₀.1 + C b * X, hmem⟩, ?_⟩
      rw [hΦ, ← hb]
      have hc0 : (C f₀.1 + C b * X : A[X]).coeff 0 = f₀.1 := by
        simp [coeff0_mul]
      have hc1 : (C f₀.1 + C b * X : A[X]).coeff 1 = b := by
        simp [coeff1_mul]
      refine Prod.ext ?_ ?_
      · show I.toCotangent ⟨(C f₀.1 + C b * X : A[X]).coeff 0, _⟩ = I.toCotangent f₀
        congr 1
        exact Subtype.ext hc0
      · show Ideal.Quotient.mk I ((C f₀.1 + C b * X : A[X]).coeff 1) =
          Ideal.Quotient.mk I b
        rw [hc1]
  refine ⟨LinearEquiv.ofBijective Φ hbij, ?_, ?_⟩
  · intro p hp
    refine ⟨(memK p).mp hp, ?_⟩
    show Φ (K.toCotangent ⟨p, hp⟩) = _
    rw [hΦ]
  · intro a q q' hq'
    have hcoeff : ∀ r : A[X],
        (Polynomial.eval₂ (C : A →+* A[X]) (C a * X) r).coeff 0 = r.coeff 0 ∧
        (Polynomial.eval₂ (C : A →+* A[X]) (C a * X) r).coeff 1 = a * r.coeff 1 := by
      intro r
      induction r using Polynomial.induction_on with
      | C b => simp
      | add r₁ r₂ ih₁ ih₂ =>
          simp only [Polynomial.eval₂_add, coeff_add]
          exact ⟨by rw [ih₁.1, ih₂.1], by rw [ih₁.2, ih₂.2, mul_add]⟩
      | monomial n b ih =>
          obtain ⟨ih0, ih1⟩ := ih
          have heq : (C b * X ^ (n + 1) : A[X]) = (C b * X ^ n) * X := by
            rw [pow_succ]
            ring
          rw [heq, Polynomial.eval₂_mul, Polynomial.eval₂_X]
          simp [coeff0_mul, coeff1_mul]
          by_cases hn : n = 0
          · subst hn
            rw [pow_zero, AddMonoidAlgebra.coeff_one_zero]
            split_ifs with h
            · ring
            · exact absurd rfl h
          · simp [mul_pow, coeff0_mul, Ne.symm hn]
    have hform : ∀ (p : A[X]) (hp : p ∈ K),
        (LinearEquiv.ofBijective Φ hbij) (K.toCotangent ⟨p, hp⟩) =
          (I.toCotangent ⟨p.coeff 0, (memK p).mp hp⟩, Ideal.Quotient.mk I (p.coeff 1)) := by
      intro p hp
      show Φ (K.toCotangent ⟨p, hp⟩) = _
      rw [hΦ]
    calc (LinearEquiv.ofBijective Φ hbij) (K.toCotangent q')
        = (I.toCotangent ⟨q'.1.coeff 0, (memK q'.1).mp q'.2⟩,
            Ideal.Quotient.mk I (q'.1.coeff 1)) := hform q'.1 q'.2
      _ = (I.toCotangent ⟨q.1.coeff 0, (memK q.1).mp q.2⟩,
            a • Ideal.Quotient.mk I (q.1.coeff 1)) := by
          obtain ⟨h0, h1⟩ := hcoeff q.1
          have hc0 : q'.1.coeff 0 = q.1.coeff 0 := by rw [hq']; exact h0
          have hc1 : q'.1.coeff 1 = a * q.1.coeff 1 := by rw [hq']; exact h1
          refine Prod.ext ?_ ?_
          · show I.toCotangent ⟨q'.1.coeff 0, _⟩ =
              I.toCotangent ⟨q.1.coeff 0, _⟩
            congr 1
            exact Subtype.ext hc0
          · show Ideal.Quotient.mk I (q'.1.coeff 1) =
              a • Ideal.Quotient.mk I (q.1.coeff 1)
            rw [hc1]
            simp [Algebra.smul_def]
      _ = (((LinearEquiv.ofBijective Φ hbij) (K.toCotangent q)).1,
            a • ((LinearEquiv.ofBijective Φ hbij) (K.toCotangent q)).2) := by
          rw [hform q.1 q.2]

end HodgeAtoms
