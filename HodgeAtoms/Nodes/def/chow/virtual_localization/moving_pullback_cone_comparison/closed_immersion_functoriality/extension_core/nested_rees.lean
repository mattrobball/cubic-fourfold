module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Laurent

public section

set_option autoImplicit false

open LaurentPolynomial Ideal.extendedReesAlgebra

namespace HodgeAtoms

universe u v

/-- Extended Rees algebras under a surjection of the ring. -/
theorem exists_reesQuotient {S : Type u} {S' : Type v} [CommRing S] [CommRing S'] (π : S →+* S')
    (hπ : Function.Surjective π) (b : S) (hker : RingHom.ker π = Ideal.span {b}) (L : Ideal S) :
    ∃ φ : L.extendedReesAlgebra →+* (L.map π).extendedReesAlgebra,
      (∀ f, (φ f : LaurentPolynomial S') = AddMonoidAlgebra.mapRingHom ℤ π (f : LaurentPolynomial S)) ∧
      Function.Surjective φ ∧ φ (algebraMap S _ b) = 0 ∧ φ (tInv L) = tInv (L.map π) ∧
      ∀ f, φ f = 0 → ∃ n : ℕ, tInv L ^ n * f ∈ Ideal.span {algebraMap S L.extendedReesAlgebra b} := by
  classical
  have hc (f : LaurentPolynomial S) (n : ℤ) :
      (AddMonoidAlgebra.mapRingHom ℤ π f).coeff n = π (f.coeff n) := by
    simp
  let φ : L.extendedReesAlgebra →+* (L.map π).extendedReesAlgebra :=
    ((AddMonoidAlgebra.mapRingHom ℤ π).comp L.extendedReesAlgebra.val.toRingHom).codRestrict
      (L.map π).extendedReesAlgebra (fun f => Ideal.mem_extendedReesAlgebra_iff.mpr fun n => by
        rw [← Ideal.map_pow]
        have := Ideal.mem_map_of_mem π (Ideal.mem_extendedReesAlgebra_iff.mp f.property n)
        rwa [← hc] at this)
  have hφ : ∀ f, (φ f : LaurentPolynomial S') =
      AddMonoidAlgebra.mapRingHom ℤ π (f : LaurentPolynomial S) := fun _ => rfl
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · intro g
    have h (n : ℤ) : ∃ a ∈ L ^ n.toNat, π a = (g : LaurentPolynomial S').coeff n := by
      have := Ideal.mem_extendedReesAlgebra_iff.mp g.property n
      rw [← Ideal.map_pow] at this
      exact (Ideal.mem_map_iff_of_surjective π hπ).mp this
    choose a ha ha' using h
    refine ⟨∑ n ∈ (g : LaurentPolynomial S').coeff.support, ⟨C (a n) * T n,
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (ha n)⟩, Subtype.ext ?_⟩
    rw [hφ]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (g : LaurentPolynomial S')]
    rw [show ((∑ n ∈ (g : LaurentPolynomial S').coeff.support, (⟨C (a n) * T n,
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (ha n)⟩ : L.extendedReesAlgebra) : L.extendedReesAlgebra) :
      LaurentPolynomial S) = ∑ n ∈ (g : LaurentPolynomial S').coeff.support, C (a n) * T n from
      map_sum L.extendedReesAlgebra.val _ _, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change AddMonoidAlgebra.mapRingHom ℤ π (C (a n) * T n) = _
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, ha']
  · apply Subtype.ext
    have hb : π b = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self b
    rw [hφ]
    change AddMonoidAlgebra.mapRingHom ℤ π (algebraMap S (LaurentPolynomial S) b) = 0
    rw [← LaurentPolynomial.C_eq_algebraMap]
    change AddMonoidAlgebra.mapRingHom ℤ π (AddMonoidAlgebra.single 0 b) = 0
    rw [AddMonoidAlgebra.mapRingHom_single, hb, AddMonoidAlgebra.single_zero]
  · apply Subtype.ext
    rw [hφ, coe_tInv, coe_tInv]
    change AddMonoidAlgebra.mapRingHom ℤ π (AddMonoidAlgebra.single (-1) 1) = AddMonoidAlgebra.single (-1) 1
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  · intro f hf
    have h (n : ℤ) : ∃ c, c * b = (f : LaurentPolynomial S).coeff n := by
      rw [← Ideal.mem_span_singleton', ← hker, RingHom.mem_ker, ← hc, ← hφ, hf]
      simp
    choose c hc' using h
    let s := (f : LaurentPolynomial S).coeff.support
    let N := s.sup Int.toNat
    have hs (n : ℤ) : (if n ∈ s then c n else 0) ∈ L ^ (n - N).toNat := by
      split_ifs with hn
      · have : n.toNat ≤ N := Finset.le_sup (f := Int.toNat) hn
        rw [Int.toNat_eq_zero.mpr (by omega), pow_zero]
        rw [Ideal.one_eq_top]; exact Submodule.mem_top
      · exact zero_mem _
    refine ⟨N, Ideal.mem_span_singleton'.mpr ⟨∑ n ∈ s, ⟨C (if n ∈ s then c n else 0) * T (n - N),
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (hs n)⟩, Subtype.ext ?_⟩⟩
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, coe_tInv,
      Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap]
    refine (congrArg (· * C b) (map_sum L.extendedReesAlgebra.val _ _)).trans ?_
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (f : LaurentPolynomial S)]
    rw [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    change C (if n ∈ s then c n else 0) * T (n - N) * C b = _
    rw [ite_eq_left hn, single_eq_C_mul_T, ← hc' n, map_mul, T_pow, mul_neg_one, T_sub]
    ring

/-- To check a property of images of an extended Rees algebra it suffices to look at generators. -/
theorem rees_mem_of_generators {S : Type u} {Q : Type v} [CommRing S] [CommRing Q] (G : Set S)
    (ψ : LaurentPolynomial S →+* Q) (U : Subring Q) (h0 : ∀ s, ψ (C s) ∈ U) (h1 : ψ (T (-1)) ∈ U)
    (h2 : ∀ g ∈ G, ψ (C g * T 1) ∈ U) {x : LaurentPolynomial S}
    (hx : x ∈ (Ideal.span G).extendedReesAlgebra) : ψ x ∈ U := by
  rw [← Ideal.adjoin_eq_extendedReesAlgebra] at hx
  refine Algebra.adjoin_induction (p := fun x _ => ψ x ∈ U) ?_ ?_ ?_ ?_ hx
  · rintro x (rfl | ⟨a, ha, rfl⟩)
    · exact h1
    · refine Submodule.span_induction (p := fun a _ => ψ (C a * T 1) ∈ U) h2 ?_ ?_ ?_ ha
      · simp [U.zero_mem]
      · intro x y _ _ hx hy
        rw [map_add, add_mul, map_add]
        exact U.add_mem hx hy
      · intro r x _ hx
        rw [smul_eq_mul, (C : S →+* LaurentPolynomial S).map_mul, mul_assoc, ψ.map_mul]
        exact U.mul_mem (h0 r) hx
  · intro r
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact h0 r
  · intro x y _ _ hx hy
    rw [map_add]; exact U.add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]; exact U.mul_mem hx hy

/-- Exchange of the two parameters. -/
theorem exists_laurentSwap (R : Type u) [CommRing R] :
    ∃ σ : LaurentPolynomial (LaurentPolynomial R) →+* LaurentPolynomial (LaurentPolynomial R),
      (∀ r, σ (C (C r)) = C (C r)) ∧ (∀ n, σ (C (T n)) = T n) ∧ (∀ n, σ (T n) = C (T n)) ∧
      ∀ x, σ (σ x) = x := by
  let w {A : Type u} [CommRing A] : (LaurentPolynomial A)ˣ :=
    { val := T 1, inv := T (-1)
      val_inv := by rw [← T_add]; exact T_zero
      inv_val := by rw [← T_add]; exact T_zero }
  have hw {A : Type u} [CommRing A] (n : ℤ) : ((w ^ n : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) = T n := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      change T 1 ^ n = _
      rw [T_pow, mul_one]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      change T (-1) ^ n = _
      rw [T_pow, mul_neg_one]
  let ι : LaurentPolynomial R →+* LaurentPolynomial (LaurentPolynomial R) := eval₂ (C.comp C) w
  let σ : LaurentPolynomial (LaurentPolynomial R) →+* LaurentPolynomial (LaurentPolynomial R) :=
    eval₂ ι (Units.map C.toMonoidHom w)
  have h1 (r) : σ (C (C r)) = C (C r) := by
    simp only [σ, ι, eval₂_C, RingHom.comp_apply]
  have h2 (n) : σ (C (T n)) = T n := by
    simp only [σ, ι, eval₂_C, eval₂_T, hw]
  have h3 (n) : σ (T n) = C (T n) := by
    simp only [σ, eval₂_T]
    rw [← map_zpow]
    exact congrArg C (hw n)
  refine ⟨σ, h1, h2, h3, fun x => ?_⟩
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, h3, h2]
    congr 1
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a => rw [map_mul, map_mul, map_mul, h1, h2, h1, h3]

/-- The centre in the deformation to the first cone, for nested ideals `I ≤ J`. -/
noncomputable def nestedIdeal {R : Type u} [CommRing R] (I J : Ideal R) : Ideal I.extendedReesAlgebra :=
  Ideal.span ({x | ∃ b ∈ J, x = algebraMap R _ b} ∪
    {x | ∃ a ∈ I, (x : LaurentPolynomial R) = C a * T 1})

/-- The ideal of initial forms of degree one of `I` in the deformation of `J`. -/
noncomputable def initialIdeal {R : Type u} [CommRing R] (I J : Ideal R) : Ideal J.extendedReesAlgebra :=
  Ideal.span {x | ∃ a ∈ I, (x : LaurentPolynomial R) = C a * T 1}

/-- The deformation for nested ideals can be formed in either order. -/
theorem exists_nestedSwap {R : Type u} [CommRing R] (I J : Ideal R) (h : I ≤ J) :
    ∃ e : (nestedIdeal I J).extendedReesAlgebra ≃+* (initialIdeal I J).extendedReesAlgebra,
      (∀ r : R, e (algebraMap _ _ (algebraMap R I.extendedReesAlgebra r)) =
        algebraMap _ _ (algebraMap R J.extendedReesAlgebra r)) ∧
      e (algebraMap _ _ (tInv I)) = tInv _ ∧ e (tInv _) = algebraMap _ _ (tInv J) := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_laurentSwap R
  let j {I : Ideal R} (L : Ideal I.extendedReesAlgebra) :
      L.extendedReesAlgebra →+* LaurentPolynomial (LaurentPolynomial R) :=
    (AddMonoidAlgebra.mapRingHom ℤ I.extendedReesAlgebra.val.toRingHom).comp
      L.extendedReesAlgebra.val.toRingHom
  have jC {I : Ideal R} (L : Ideal I.extendedReesAlgebra) (s : I.extendedReesAlgebra) (n : ℤ) :
      AddMonoidAlgebra.mapRingHom ℤ I.extendedReesAlgebra.val.toRingHom (C s * T n) =
        C (s : LaurentPolynomial R) * T n := by
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T]
    rfl
  have jm {I : Ideal R} (L : Ideal I.extendedReesAlgebra) (s : I.extendedReesAlgebra) (n : ℤ)
      (hs : s ∈ L ^ n.toNat) : C (s : LaurentPolynomial R) * T n ∈ (j L).range :=
    ⟨⟨C s * T n, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr hs⟩, jC L s n⟩
  have jinj {I : Ideal R} (L : Ideal I.extendedReesAlgebra) : Function.Injective (j L) := by
    intro x y hxy
    refine Subtype.ext (AddMonoidAlgebra.mapRingHom_injective ?_ hxy)
    exact Subtype.val_injective
  have m0 {I : Ideal R} (L : Ideal I.extendedReesAlgebra) (s : I.extendedReesAlgebra) :
      C (s : LaurentPolynomial R) ∈ (j L).range := by
    have := jm L s 0 (by simp)
    rwa [T_zero, mul_one] at this
  have m1 {I : Ideal R} (L : Ideal I.extendedReesAlgebra) : T (-1) ∈ (j L).range := by
    have := jm L 1 (-1) (by simp)
    simpa using this
  have k1 (b : R) (hb : b ∈ J) : algebraMap R I.extendedReesAlgebra b ∈ nestedIdeal I J := by
    rw [nestedIdeal]; exact Ideal.subset_span (Or.inl ⟨b, hb, rfl⟩)
  have k2 (x : I.extendedReesAlgebra) (a : R) (ha : a ∈ I) (hx : (x : LaurentPolynomial R) = C a * T 1) :
      x ∈ nestedIdeal I J := by
    rw [nestedIdeal]; exact Ideal.subset_span (Or.inr ⟨a, ha, hx⟩)
  have k3 (x : J.extendedReesAlgebra) (a : R) (ha : a ∈ I) (hx : (x : LaurentPolynomial R) = C a * T 1) :
      x ∈ initialIdeal I J := by
    rw [initialIdeal]; exact Ideal.subset_span ⟨a, ha, hx⟩
  have cT (a : R) (I : Ideal R) (ha : a ∈ I) : C a * T 1 ∈ I.extendedReesAlgebra :=
    Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)
  have mr {I : Ideal R} (L : Ideal I.extendedReesAlgebra) (r : R) : C (C r) ∈ (j L).range := by
    have := m0 L (algebraMap R _ r)
    rwa [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap] at this
  -- images of the first ring lie in the second
  have fwd (x : (nestedIdeal I J).extendedReesAlgebra) : σ (j _ x) ∈ (j (initialIdeal I J)).range := by
    refine rees_mem_of_generators _ (σ.comp (AddMonoidAlgebra.mapRingHom ℤ
      I.extendedReesAlgebra.val.toRingHom)) _ (fun s => ?_) ?_ ?_ x.property
    · have e : (σ.comp (AddMonoidAlgebra.mapRingHom ℤ I.extendedReesAlgebra.val.toRingHom)) (C s) =
          (σ.comp C) (s : LaurentPolynomial R) := by
        have := jC (nestedIdeal I J) s 0
        rw [T_zero, mul_one, T_zero, mul_one] at this
        rw [RingHom.comp_apply, this]; rfl
      rw [e]
      have hs : (s : LaurentPolynomial R) ∈ (Ideal.span (I : Set R)).extendedReesAlgebra := by
        rw [Ideal.span_eq]; exact s.property
      refine rees_mem_of_generators (I : Set R) (σ.comp C) _ (fun r => ?_) ?_ (fun a ha => ?_) hs
      · rw [RingHom.comp_apply, h1]; exact mr _ r
      · rw [RingHom.comp_apply, h2]; exact m1 _
      · rw [RingHom.comp_apply, map_mul, map_mul, h1, h2]
        have hm : algebraMap R J.extendedReesAlgebra a ∈ initialIdeal I J := by
          have : algebraMap R J.extendedReesAlgebra a = tInv J * ⟨C a * T 1, cT a J (h ha)⟩ := by
            apply Subtype.ext
            rw [MulMemClass.coe_mul, coe_tInv, Subalgebra.coe_algebraMap,
              ← LaurentPolynomial.C_eq_algebraMap]
            change C a = T (-1) * (C a * T 1)
            rw [T_mul, mul_assoc, ← T_add]
            exact (mul_one _).symm.trans (congrArg (C a * ·) T_zero.symm)
          rw [this]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
        have := jm (initialIdeal I J) _ 1 (by simpa using hm)
        rwa [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap] at this
    · have := jC (nestedIdeal I J) 1 (-1)
      rw [map_one, one_mul] at this
      rw [RingHom.comp_apply, this, OneMemClass.coe_one, map_one, one_mul, h3]
      have := m0 (initialIdeal I J) (tInv J)
      rwa [coe_tInv] at this
    · rintro g (⟨b, hb, rfl⟩ | ⟨a, ha, hg⟩)
      · rw [RingHom.comp_apply, jC (nestedIdeal I J), Subalgebra.coe_algebraMap,
          ← LaurentPolynomial.C_eq_algebraMap, map_mul, h1, h3, ← map_mul]
        exact m0 (initialIdeal I J) ⟨C b * T 1, cT b J hb⟩
      · rw [RingHom.comp_apply, jC (nestedIdeal I J), hg, map_mul, map_mul, map_mul, h1, h2, h3,
          mul_right_comm, ← map_mul]
        exact jm (initialIdeal I J) ⟨C a * T 1, cT a J (h ha)⟩ 1 (by simpa using k3 ⟨C a * T 1, cT a J (h ha)⟩ a ha rfl)
  have bwd (x : (initialIdeal I J).extendedReesAlgebra) : σ (j _ x) ∈ (j (nestedIdeal I J)).range := by
    refine rees_mem_of_generators _ (σ.comp (AddMonoidAlgebra.mapRingHom ℤ
      J.extendedReesAlgebra.val.toRingHom)) _ (fun s => ?_) ?_ ?_ x.property
    · have e : (σ.comp (AddMonoidAlgebra.mapRingHom ℤ J.extendedReesAlgebra.val.toRingHom)) (C s) =
          (σ.comp C) (s : LaurentPolynomial R) := by
        have := jC (initialIdeal I J) s 0
        rw [T_zero, mul_one, T_zero, mul_one] at this
        rw [RingHom.comp_apply, this]; rfl
      rw [e]
      have hs : (s : LaurentPolynomial R) ∈ (Ideal.span (J : Set R)).extendedReesAlgebra := by
        rw [Ideal.span_eq]; exact s.property
      refine rees_mem_of_generators (J : Set R) (σ.comp C) _ (fun r => ?_) ?_ (fun a ha => ?_) hs
      · rw [RingHom.comp_apply, h1]; exact mr _ r
      · rw [RingHom.comp_apply, h2]; exact m1 _
      · rw [RingHom.comp_apply, map_mul, map_mul, h1, h2]
        have := jm (nestedIdeal I J) (algebraMap R _ a) 1
          (by simpa using k1 a ha)
        rwa [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap] at this
    · have := jC (initialIdeal I J) 1 (-1)
      rw [map_one, one_mul] at this
      rw [RingHom.comp_apply, this, OneMemClass.coe_one, map_one, one_mul, h3]
      have := m0 (nestedIdeal I J) (tInv I)
      rwa [coe_tInv] at this
    · rintro g ⟨a, ha, hg⟩
      rw [RingHom.comp_apply, jC (initialIdeal I J), hg, map_mul, map_mul, map_mul, h1, h2, h3,
        mul_right_comm, ← map_mul]
      exact jm (nestedIdeal I J) ⟨C a * T 1, cT a I ha⟩ 1
        (by simpa using k2 ⟨C a * T 1, cT a I ha⟩ a ha rfl)
  choose e he using fwd
  choose e' he' using bwd
  let E : (nestedIdeal I J).extendedReesAlgebra ≃+* (initialIdeal I J).extendedReesAlgebra :=
    { toFun := e
      invFun := e'
      left_inv := fun x => jinj _ (by rw [he', he, h4])
      right_inv := fun x => jinj _ (by rw [he, he', h4])
      map_mul' := fun x y => jinj _ (by rw [map_mul, he, he, he, map_mul, map_mul])
      map_add' := fun x y => jinj _ (by rw [map_add, he, he, he, map_add, map_add]) }
  have hj {I : Ideal R} (L : Ideal I.extendedReesAlgebra) (s : I.extendedReesAlgebra) :
      j L (algebraMap _ _ s) = C (s : LaurentPolynomial R) := by
    have := jC L s 0
    rw [T_zero, mul_one, T_zero, mul_one] at this
    exact this
  have ht {I : Ideal R} (L : Ideal I.extendedReesAlgebra) : j L (tInv L) = T (-1) := by
    have := jC L 1 (-1)
    rw [map_one, one_mul, OneMemClass.coe_one, map_one, one_mul] at this
    refine Eq.trans ?_ this
    exact congrArg (AddMonoidAlgebra.mapRingHom ℤ I.extendedReesAlgebra.val.toRingHom) (coe_tInv L)
  refine ⟨E, fun r => jinj _ ?_, jinj _ ?_, jinj _ ?_⟩
  · refine (he _).trans ?_
    rw [hj, hj, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
      ← LaurentPolynomial.C_eq_algebraMap, h1]
  · refine (he _).trans ?_
    rw [hj, ht, coe_tInv, h2]
  · refine (he _).trans ?_
    rw [ht, hj, coe_tInv, h3]

/-- **The first axis for nested ideals.** Let `G` be the coordinate ring of the normal cone of `M`: the
extended Rees algebra of `I` modulo its parameter. The two-parameter ring maps onto the extended Rees algebra
of the ideal of `W` in `G`. The kernel is generated by the first parameter, up to torsion in the second. -/
theorem exists_nestedAxis {R : Type u} [CommRing R] (I J : Ideal R) {G : Type v} [CommRing G]
    (π : I.extendedReesAlgebra →+* G) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {tInv I}) :
    ∃ φ : (nestedIdeal I J).extendedReesAlgebra →+* ((nestedIdeal I J).map π).extendedReesAlgebra,
      Function.Surjective φ ∧ φ (algebraMap I.extendedReesAlgebra _ (tInv I)) = 0 ∧
      φ (tInv (nestedIdeal I J)) = tInv ((nestedIdeal I J).map π) ∧
      ∀ f, φ f = 0 → ∃ n : ℕ, tInv (nestedIdeal I J) ^ n * f ∈
        Ideal.span {algebraMap I.extendedReesAlgebra (nestedIdeal I J).extendedReesAlgebra (tInv I)} := by
  obtain ⟨φ, -, hs, h0, h1, h2⟩ := exists_reesQuotient π hπ (tInv I) hker (nestedIdeal I J)
  exact ⟨φ, hs, h0, h1, h2⟩

/-- **The second axis for nested ideals.** Let `I ≤ J` and let `G` be the coordinate ring of the normal cone
of `W`: the extended Rees algebra of `J` modulo its parameter. The two-parameter ring maps onto the extended
Rees algebra of the ideal of initial forms of `I` in `G`. The kernel is generated by the second parameter, up
to torsion in the first. -/
theorem exists_initialAxis {R : Type u} [CommRing R] (I J : Ideal R) (h : I ≤ J) {G : Type v} [CommRing G]
    (π : J.extendedReesAlgebra →+* G) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {tInv J}) :
    ∃ φ : (nestedIdeal I J).extendedReesAlgebra →+* ((initialIdeal I J).map π).extendedReesAlgebra,
      Function.Surjective φ ∧ φ (tInv (nestedIdeal I J)) = 0 ∧
      φ (algebraMap I.extendedReesAlgebra _ (tInv I)) = tInv ((initialIdeal I J).map π) ∧
      ∀ f, φ f = 0 → ∃ n : ℕ,
        algebraMap I.extendedReesAlgebra (nestedIdeal I J).extendedReesAlgebra (tInv I) ^ n * f ∈
          Ideal.span {tInv (nestedIdeal I J)} := by
  obtain ⟨φ, -, hs, h0, h1, h2⟩ := exists_reesQuotient π hπ (tInv J) hker (initialIdeal I J)
  obtain ⟨e, -, e1, e2⟩ := exists_nestedSwap I J h
  refine ⟨φ.comp e.toRingHom, hs.comp e.surjective, ?_, ?_, fun f hf => ?_⟩
  · exact (congrArg φ e2).trans h0
  · exact (congrArg φ e1).trans h1
  · obtain ⟨n, hn⟩ := h2 (e f) hf
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨e.symm g, e.injective ?_⟩⟩
    rw [map_mul, map_mul, map_pow, e.apply_symm_apply, e1, e2]
    exact hg

end HodgeAtoms
