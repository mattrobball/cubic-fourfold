module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra.param_mem_nonZeroDivisors_of_saturation
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Algebra.DirectSum.Ring

/-!
# The special fibre of the saturated closure

For ideals `q` and `J` of a commutative ring `R` with `J ≤ q`, let `B = R[t, J t⁻¹]` be the
extended Rees algebra of `J` (project convention: `t` is the parameter with special fibre
`t = 0`), let `qB` be the extension of `q` to `B` and let `qB : t^∞ := ⨆ i, qB.colon {t^i}` be its
`t`-saturation. Then

  `B ⧸ (t ⊔ qB : t^∞) ≃+* R ⧸ q`.

This is the special fibre of the strict transform: on each Rees chart of a deformation to the
normal cone, the closure of the inverse image of `V(q) ∖ V(t)` is `Spec (B ⧸ qB : t^∞)`, its
special fibre (computed here) is `Spec (R ⧸ q)`, and flatness over the affine line is the
nonzerodivisor lemma `param_mem_of_param_mul_mem_saturation`. Together they are the algebraic
core of the strict-transform step (OPEN A) in `moving_pullback_self_intersection`.

The proof is elementary: the symbol map `B → gr_J(R)` has kernel `(t)`, and the composite
`B → R ⧸ q` is evaluation at the constant coefficient followed by reduction mod `q`; both
inclusions of the kernel with `(t) ⊔ qB : t^∞` are checked coefficient by coefficient.
-/

public section

open LaurentPolynomial

namespace HodgeAtoms

universe u

variable {R : Type u} [CommRing R]

/-! ### The associated graded ring of the zero ideal -/

/-- The degree-`n` piece of the associated graded ring of the zero ideal is a subsingleton for
`n ≠ 0`: it is a quotient of the zero module. -/
theorem subsingleton_gradedPiece_zeroIdeal (S : Type u) [CommRing S] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton ((0 : Ideal S).GradedPiece n) := by
  refine ⟨fun y z => ?_⟩
  induction y using Submodule.Quotient.induction_on with | _ a =>
  induction z using Submodule.Quotient.induction_on with | _ b =>
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
    show (0 : Ideal S) ^ (n + 1) = ⊥ from
      (zero_pow (Nat.succ_ne_zero n)).trans Ideal.zero_eq_bot, Ideal.mem_bot]
  have h2 : ∀ x : ↥((0 : Ideal S) ^ n), (x : S) = 0 := fun x => by
    have h : Subtype.val x ∈ (⊥ : Ideal S) :=
      Eq.mp (congrArg (Membership.mem · (Subtype.val x))
        ((zero_pow hn).trans Ideal.zero_eq_bot)) x.2
    exact Ideal.mem_bot.mp h
  rw [h2 a, h2 b, sub_zero]

/-- The algebra map onto the degree-zero piece is surjective: the higher pieces vanish. -/
theorem algebraMap_zeroAssociatedGraded_surjective (S : Type u) [CommRing S]
    (x : (0 : Ideal S).AssociatedGraded) :
    ∃ s : S, algebraMap S (0 : Ideal S).AssociatedGraded s = x := by
  classical
  have hzero : ∀ (n : ℕ) (_ : n ≠ 0) (y : (0 : Ideal S).GradedPiece n), y = 0 :=
    fun n hn y => @Subsingleton.elim _ (subsingleton_gradedPiece_zeroIdeal S n hn) y 0
  have key : x = DirectSum.of (0 : Ideal S).GradedPiece 0 (x 0) := by
    apply DirectSum.ext fun n => ?_
    rw [DirectSum.of_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [dite_eq_right (fun h' => hn h'.symm)]; exact hzero n hn (x n)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x 0)
  refine ⟨(a : S), ?_⟩
  rw [key, ← ha, ← Ideal.AssociatedGraded.mk_apply, ← Ideal.AssociatedGraded.mk_zero]

/-- The associated graded ring of the zero ideal is the base ring. -/
noncomputable def zeroAssociatedGradedEquiv (S : Type u) [CommRing S] :
    S ≃+* (0 : Ideal S).AssociatedGraded :=
  RingEquiv.ofBijective (algebraMap S (0 : Ideal S).AssociatedGraded)
    ⟨fun {a b} hab => by
        have hker : a - b ∈ RingHom.ker (algebraMap S (0 : Ideal S).AssociatedGraded) := by
          rw [RingHom.mem_ker, map_sub, hab, sub_self]
        rw [Ideal.AssociatedGraded.ker_algebraMap, Ideal.zero_eq_bot, Ideal.mem_bot] at hker
        exact sub_eq_zero.mp hker,
      algebraMap_zeroAssociatedGraded_surjective S⟩

/-! ### The special fibre map -/

/-- The special fibre map `gr_P(R) →+* R ⧸ q` for `P ≤ q`: the class of `x ∈ P ^ n` dies for
`n ≥ 1` and maps to `x mod q` for `n = 0`. -/
noncomputable def specialFibreHom (P q : Ideal R) (h : P ≤ q) :
    P.AssociatedGraded →+* (R ⧸ q) :=
  (zeroAssociatedGradedEquiv (R ⧸ q)).symm.toRingHom.comp
    (Ideal.AssociatedGraded.map (Ideal.Quotient.mk q) (by
      intro r hr
      rw [Ideal.mem_comap, Ideal.zero_eq_bot, Ideal.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hr)))

/-- The special fibre map is the expected one on the degree-zero piece. -/
@[simp]
theorem specialFibreHom_algebraMap (P q : Ideal R) (h : P ≤ q) (r : R) :
    specialFibreHom P q h (algebraMap R P.AssociatedGraded r) = Ideal.Quotient.mk q r := by
  unfold specialFibreHom
  rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_algebraMap]
  exact RingEquiv.symm_apply_apply _ _

/-- The special fibre map on a homogeneous element: `n = 0` gives `x mod q`, `n ≥ 1` gives `0`. -/
theorem specialFibreHom_mk (P q : Ideal R) (h : P ≤ q) (n : ℕ) (x : ↥(P ^ n)) :
    specialFibreHom P q h (Ideal.AssociatedGraded.mk P n x) =
      if _h0 : n = 0 then Ideal.Quotient.mk q (x : R) else 0 := by
  classical
  unfold specialFibreHom
  rw [RingHom.comp_apply, Ideal.AssociatedGraded.map_mk]
  by_cases hn : n = 0
  · subst hn
    rw [dite_eq_left rfl, Ideal.AssociatedGraded.mk_zero]
    exact RingEquiv.symm_apply_apply _ _
  · rw [dite_eq_right hn]
    have := subsingleton_gradedPiece_zeroIdeal (R ⧸ q) n hn
    rw [Ideal.AssociatedGraded.mk_apply,
      Subsingleton.elim (Submodule.Quotient.mk _ : (0 : Ideal (R ⧸ q)).GradedPiece n) 0,
      map_zero, map_zero]

/-! ### Passing to the constant coefficient -/

/-- Every coefficient of an element of the extension of `q` to the extended Rees algebra lies in
`q`. -/
theorem coeff_mem_of_mem_map_algebraMap (J : Ideal R) (q : Ideal R) (m : ℤ)
    {y : extendedReesAlgebra J}
    (hy : y ∈ Ideal.map (algebraMap R (extendedReesAlgebra J)) q) :
    (y : LaurentPolynomial R).coeff m ∈ q := by
  classical
  let P' : Ideal (extendedReesAlgebra J) :=
    {
    carrier := { y : extendedReesAlgebra J | ∀ m : ℤ, (y : LaurentPolynomial R).coeff m ∈ q }
    add_mem' := fun {a b} ha hb => fun m => by
      show ((a : LaurentPolynomial R) + (b : LaurentPolynomial R)).coeff m ∈ q
      rw [AddMonoidAlgebra.coeff_add]
      exact Ideal.add_mem _ (ha m) (hb m)
    zero_mem' := fun m => Ideal.zero_mem _
    smul_mem' := fun r {y} hy m => by
      rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Ideal.sum_mem q fun m₁ _ => ?_
      rw [Finsupp.sum]
      refine Ideal.sum_mem q fun m₂ _ => ?_
      split_ifs with h
      · exact Ideal.mul_mem_left q _ (hy m₂)
      · exact Ideal.zero_mem q }
  have hqP : q ≤ P'.comap (algebraMap R (extendedReesAlgebra J)) := by
    intro r hr
    rw [Ideal.mem_comap]
    have hcoe : (algebraMap R (extendedReesAlgebra J) r : LaurentPolynomial R) =
        LaurentPolynomial.C r := by
      rw [Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    intro m
    rw [hcoe, ← mul_one (LaurentPolynomial.C r), ← LaurentPolynomial.T_zero,
      LaurentPolynomial.coeff_C_mul_T]
    split_ifs with h
    · subst h; exact hr
    · exact Ideal.zero_mem _
  have hy' : y ∈ P' :=
    Ideal.span_le.mpr (by
      rw [Set.image_subset_iff]
      exact fun a ha => Ideal.mem_comap.mp (hqP ha)) hy
  exact hy' m

/-- The parameter of the extended Rees algebra, raised to a natural power, is the corresponding
Laurent monomial. -/
theorem param_pow (J : Ideal R) (i : ℕ) :
    extendedReesAlgebra.param J ^ i =
      ⟨LaurentPolynomial.T (i : ℤ), fun m => by
        rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · subst h
          rw [show (-(i : ℤ)).toNat = 0 from Int.toNat_eq_zero.mpr (by omega)]
          simp
        · exact Ideal.zero_mem _⟩ := by
  induction i with
  | zero =>
      apply Subtype.ext
      show ((1 : extendedReesAlgebra J) : LaurentPolynomial R) = LaurentPolynomial.T 0
      rw [LaurentPolynomial.T_zero]
      rfl
  | succ i ih =>
      rw [pow_succ, ih]
      have hTmul : ∀ a b : ℤ, (T a : R[T;T⁻¹]) * T b = T (a + b) := fun a b => by
        show (AddMonoidAlgebra.single a 1 : R[T;T⁻¹]) * AddMonoidAlgebra.single b 1 =
          AddMonoidAlgebra.single (a + b) 1
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, extendedReesAlgebra.param_coe]
      show (T (i : ℤ) : R[T;T⁻¹]) * T 1 = T ((i + 1 : ℕ) : ℤ)
      rw [hTmul, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring]

/-- The parameter, raised to a natural power, coerces to the Laurent monomial (no proof
opaque component). -/
theorem param_pow_coe (J : Ideal R) (i : ℕ) :
    ((extendedReesAlgebra.param J ^ i : extendedReesAlgebra J) : LaurentPolynomial R) =
      LaurentPolynomial.T (i : ℤ) := by
  rw [param_pow]

/-- The coefficient of the constant term of an element of the saturation is in `q`. -/
theorem coeff_zero_of_mem_saturation (J q : Ideal R) {x : extendedReesAlgebra J}
    (hx : x ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i}) :
    (x : LaurentPolynomial R).coeff 0 ∈ q := by
  classical
  have hMono : Monotone fun i => (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i} := by
    intro i j hij
    show (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon {extendedReesAlgebra.param J ^ i} ≤
      (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon {extendedReesAlgebra.param J ^ j}
    intro z hz
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz ⊢
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    rw [show z * extendedReesAlgebra.param J ^ (i + k) =
        extendedReesAlgebra.param J ^ k * (z * extendedReesAlgebra.param J ^ i) by
        rw [pow_add]; ring]
    have h := Submodule.smul_mem (Ideal.map (algebraMap R (extendedReesAlgebra J)) q)
      (extendedReesAlgebra.param J ^ k) hz
    rwa [smul_eq_mul] at h
  have hDir : Directed (· ≤ ·) fun i =>
      (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i} :=
    fun i j => ⟨max i j, hMono (le_max_left _ _), hMono (le_max_right _ _)⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hDir).mp hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hi
  have hparam : ((extendedReesAlgebra.param J ^ i : extendedReesAlgebra J) :
      LaurentPolynomial R) = LaurentPolynomial.T (i : ℤ) := by
    rw [param_pow]
  have hcoeff : (x * extendedReesAlgebra.param J ^ i : LaurentPolynomial R).coeff (i : ℤ) =
      (x : LaurentPolynomial R).coeff 0 := by
    show ((x : LaurentPolynomial R) *
        ((extendedReesAlgebra.param J ^ i : extendedReesAlgebra J) : LaurentPolynomial R)).coeff
          (i : ℤ) = (x : LaurentPolynomial R).coeff 0
    rw [hparam, LaurentPolynomial.coeff_mul_T, sub_self]
  exact hcoeff ▸ coeff_mem_of_mem_map_algebraMap J q (i : ℤ) hi

/-- The special fibre map of the symbol: contraction to the constant coefficient, reduced mod
`q`. -/
theorem specialFibreHom_symbol_apply (J q : Ideal R) (h : J ≤ q) (x : extendedReesAlgebra J) :
    specialFibreHom J q h ((extendedReesAlgebra.symbol J) x) =
      Ideal.Quotient.mk q ((x : LaurentPolynomial R).coeff 0) := by
  classical
  rw [extendedReesAlgebra.symbol_apply]
  set z := extendedReesAlgebra.invertEquiv J x with hz
  have hz2 : ∀ n : ℤ, z.1.coeff n ∈ J ^ n.toNat :=
    Ideal.mem_extendedReesAlgebra_iff.mp z.property
  have hterm : ∀ n ∈ z.1.coeff.support,
      specialFibreHom J q h (Ideal.extendedReesAlgebra.toAssociatedGraded J
        ⟨LaurentPolynomial.C (z.1.coeff n) * LaurentPolynomial.T n,
          Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr
            (hz2 n)⟩) = if n = 0 then Ideal.Quotient.mk q
              ((z : LaurentPolynomial R).coeff 0) else 0 := by
    intro n hn
    by_cases hpos : 0 < n
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) :=
        ⟨n.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
      rw [Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast J
          (by simpa using hz2 (m : ℤ)),
        specialFibreHom_mk, dite_eq_right (by omega : m ≠ 0),
        ite_eq_right (Int.natCast_ne_zero_iff_pos.mpr (by omega))]
    · by_cases hzero : n = 0
      · subst hzero
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_natCast J
            (by simp),
          specialFibreHom_mk, dite_eq_left rfl, ite_eq_left rfl]
      · have hneg : n < 0 := by omega
        rw [Ideal.extendedReesAlgebra.toAssociatedGraded_C_mul_T_of_neg J hneg, map_zero,
          ite_eq_right (ne_of_lt hneg)]
  have hdecomp := Ideal.extendedReesAlgebra.as_sum_support z
  rw [hdecomp, map_sum, map_sum]
  trans ∑ n ∈ z.1.coeff.support,
      (if n = 0 then Ideal.Quotient.mk q ((z : LaurentPolynomial R).coeff 0) else 0)
  · exact Finset.sum_congr rfl fun n hn => hterm n hn
  · rw [Finset.sum_ite_eq']
    have hzeq : (z : LaurentPolynomial R).coeff 0 = (x : LaurentPolynomial R).coeff 0 := by
      have h1 : (z : LaurentPolynomial R) = invert (x : LaurentPolynomial R) := by
        rw [hz]
        exact extendedReesAlgebra.invertEquiv_apply J x
      rw [h1, LaurentPolynomial.invert_apply, neg_zero]
    by_cases h0 : (0 : ℤ) ∈ z.1.coeff.support
    · rw [ite_eq_left h0, hzeq]
    · rw [ite_eq_right h0]
      have hz0 : z.1.coeff 0 = 0 := by
        rw [Finsupp.notMem_support_iff] at h0
        exact h0
      rw [← hzeq, show (z : LaurentPolynomial R).coeff 0 = z.1.coeff 0 from rfl, hz0, map_zero]


/-! ### The special fibre quotient -/

/-- The special fibre map for the saturated closure: for `J ≤ q`, the quotient of the extended
Rees algebra `B = R[t, J t⁻¹]` by the parameter together with the `t`-saturation of the
extension `qB` is canonically `R ⧸ q`. On each Rees chart of a deformation to the normal cone,
the special fibre of the strict transform of `V(q)` is `Spec (R ⧸ q)`. -/
noncomputable def specialFibreQuotientEquiv (J q : Ideal R) (h : J ≤ q) :
    extendedReesAlgebra J ⧸
      (Ideal.span {extendedReesAlgebra.param J} ⊔
        ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i}) ≃+* (R ⧸ q) := by
  classical
  set B := extendedReesAlgebra J with hB
  let φ : B →+* (R ⧸ q) := (specialFibreHom J q h).comp (extendedReesAlgebra.symbol J).toRingHom
  have hφ : ∀ x : B, φ x = Ideal.Quotient.mk q ((x : LaurentPolynomial R).coeff 0) :=
    fun x => specialFibreHom_symbol_apply J q h x
  have hsatker : ∀ y : B,
      y ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
        {extendedReesAlgebra.param J ^ i} → φ y = 0 := by
    intro y hy
    rw [hφ y]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (coeff_zero_of_mem_saturation J q hy)
  have hspanker : ∀ y : B, y ∈ Ideal.span {extendedReesAlgebra.param J} → φ y = 0 := by
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hparam0 : φ (extendedReesAlgebra.param J) = 0 := by
      show specialFibreHom J q h (extendedReesAlgebra.symbol J (extendedReesAlgebra.param J)) = 0
      rw [extendedReesAlgebra.symbol_parameter J (extendedReesAlgebra.param J)
        (extendedReesAlgebra.param_coe J), map_zero]
    rw [map_mul, hparam0, mul_zero]
  have hIφ : ∀ a : B, a ∈ Ideal.span {extendedReesAlgebra.param J} ⊔
      ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
        {extendedReesAlgebra.param J ^ i} → φ a = 0 := by
    intro a ha
    rw [Submodule.mem_sup] at ha
    obtain ⟨y, hy, z, hz, rfl⟩ := ha
    rw [map_add, hspanker y hy, hsatker z hz, add_zero]
  -- the hard direction: the kernel is contained in the span-sup-saturation
  have hker : RingHom.ker φ = Ideal.span {extendedReesAlgebra.param J} ⊔
      ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
        {extendedReesAlgebra.param J ^ i} := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      rw [hφ x] at hx
      have h0 : (x : LaurentPolynomial R).coeff 0 ∈ q :=
        Ideal.Quotient.eq_zero_iff_mem.mp hx
      set f := (x : LaurentPolynomial R) with hf
      have hx2 : ∀ m : ℤ, f.coeff m ∈ J ^ (-m).toNat := fun m => x.2 m
      have hsum : f = ∑ n ∈ f.coeff.support,
          LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n := by
        ext a
        simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
        simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
        rw [Finset.sum_apply', Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          rw [Finsupp.single_eq_of_ne' hb]
        · intro ha
          rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp ha]
      have hsplit : f.coeff.support =
          (f.coeff.support.filter fun n => 0 < n) ∪
            (f.coeff.support.filter fun n => n < 0) ∪
              (f.coeff.support.filter fun n => n = 0) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          rcases lt_trichotomy n 0 with h1 | h1 | h1
          · exact Or.inl (Or.inr ⟨h, h1⟩)
          · exact Or.inr ⟨h, h1⟩
          · exact Or.inl (Or.inl ⟨h, h1⟩)
        · intro h
          rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> exact h1
      have hd1 : Disjoint
          ((f.coeff.support.filter fun n => 0 < n) ∪ (f.coeff.support.filter fun n => n < 0))
          (f.coeff.support.filter fun n => n = 0) := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro n hn hm
        · simp only [Finset.mem_filter] at hn hm
          omega
        · simp only [Finset.mem_filter] at hn hm
          omega
      have hd2 : Disjoint (f.coeff.support.filter fun n => 0 < n)
          (f.coeff.support.filter fun n => n < 0) := by
        rw [Finset.disjoint_left]
        intro n hn hn'
        simp only [Finset.mem_filter] at hn hn'
        omega
      have hSZ : ∑ n ∈ f.coeff.support.filter (fun n => n = 0),
          LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n =
            LaurentPolynomial.C (f.coeff 0) := by
        by_cases h0mem : (0 : ℤ) ∈ f.coeff.support
        · have hz : f.coeff.support.filter (fun n => n = 0) = {0} := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨_, h1⟩; exact h1
            · intro h1; subst h1; exact ⟨h0mem, rfl⟩
          rw [hz, Finset.sum_singleton, LaurentPolynomial.T_zero, mul_one]
        · have hz : f.coeff.support.filter (fun n => n = 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro n hn h0'
            subst h0'
            exact h0mem hn
          rw [hz, Finset.sum_empty]
          have h00 : f.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0mem
          rw [h00, map_zero]
      have hxsum : f = LaurentPolynomial.C (f.coeff 0) +
          (∑ n ∈ f.coeff.support.filter fun n => 0 < n,
            LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n) +
          (∑ n ∈ f.coeff.support.filter fun n => n < 0,
            LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n) := by
        conv_lhs => rw [hsum, hsplit, Finset.sum_union hd1, Finset.sum_union hd2, hSZ]
        ring
      set posLaurent : LaurentPolynomial R :=
        ∑ n ∈ f.coeff.support.filter fun n => 0 < n,
          LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n with hpl
      set pos'Laurent : LaurentPolynomial R :=
        ∑ n ∈ f.coeff.support.filter fun n => 0 < n,
          LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T (n - 1) with hp'l
      set negLaurent : LaurentPolynomial R :=
        ∑ n ∈ f.coeff.support.filter fun n => n < 0,
          LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n with hnl
      have hposB : posLaurent ∈ extendedReesAlgebra J := by
        show ∀ m : ℤ, posLaurent.coeff m ∈ J ^ (-m).toNat
        intro m
        by_cases hm : 0 ≤ m
        · rw [show (-m).toNat = 0 from Int.toNat_eq_zero.mpr (by omega)]
          simp
        · have hterm : ∀ n ∈ f.coeff.support.filter (fun n => 0 < n),
              (LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n).coeff m = 0 := by
            intro n hn
            rw [LaurentPolynomial.coeff_C_mul_T]
            split_ifs with h
            · exfalso
              simp only [Finset.mem_filter] at hn
              omega
            · rfl
          rw [hpl, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_zero hterm]
          exact Ideal.zero_mem _
      have hpos'B : pos'Laurent ∈ extendedReesAlgebra J := by
        show ∀ m : ℤ, pos'Laurent.coeff m ∈ J ^ (-m).toNat
        intro m
        by_cases hm : 0 ≤ m
        · rw [show (-m).toNat = 0 from Int.toNat_eq_zero.mpr (by omega)]
          simp
        · have hterm : ∀ n ∈ f.coeff.support.filter (fun n => 0 < n),
              (LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T (n - 1)).coeff m = 0 := by
            intro n hn
            rw [LaurentPolynomial.coeff_C_mul_T]
            split_ifs with h
            · exfalso
              simp only [Finset.mem_filter] at hn
              omega
            · rfl
          rw [hp'l, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_zero hterm]
          exact Ideal.zero_mem _
      have hnegB : negLaurent ∈ extendedReesAlgebra J := by
        show ∀ m : ℤ, negLaurent.coeff m ∈ J ^ (-m).toNat
        intro m
        by_cases hm : 0 ≤ m
        · rw [show (-m).toNat = 0 from Int.toNat_eq_zero.mpr (by omega)]
          simp
        · rw [hnl, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
          by_cases hm' : m ∈ f.coeff.support.filter (fun n => n < 0)
          · rw [Finset.sum_eq_single m]
            · rw [LaurentPolynomial.coeff_C_mul_T]
              split_ifs with h
              · exact hx2 m
              · exact absurd rfl h
            · intro b _ hb
              rw [LaurentPolynomial.coeff_C_mul_T]
              split_ifs with h
              · exact absurd h hb
              · rfl
            · intro ha
              exact absurd hm' ha
          · have hzero : ∀ n ∈ f.coeff.support.filter (fun n => n < 0),
                (LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n).coeff m = 0 := by
              intro n hn
              rw [LaurentPolynomial.coeff_C_mul_T]
              split_ifs with h
              · exfalso
                subst h
                exact hm' hn
              · rfl
            rw [Finset.sum_eq_zero hzero]
            exact Ideal.zero_mem _
      set posB : B := ⟨posLaurent, hposB⟩ with hposBdef
      set pos'B : B := ⟨pos'Laurent, hpos'B⟩ with hpos'Bdef
      set negB : B := ⟨negLaurent, hnegB⟩ with hnegBdef
      have hpos_eq : posB = extendedReesAlgebra.param J * pos'B := by
        apply Subtype.ext
        have hcoe : ((extendedReesAlgebra.param J * pos'B : extendedReesAlgebra J) :
            LaurentPolynomial R) =
            LaurentPolynomial.T 1 * pos'Laurent := by
          rw [Subalgebra.coe_mul, extendedReesAlgebra.param_coe J]
        rw [hcoe]
        show posLaurent = LaurentPolynomial.T 1 * pos'Laurent
        rw [hpl, hp'l, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : (1 : ℤ) ≤ n := by
          simp only [Finset.mem_filter] at hn
          omega
        rw [mul_comm (LaurentPolynomial.T (1 : ℤ)), mul_assoc, ← LaurentPolynomial.T_add]
        congr 2
        ring
      have hneg_colon : ∀ N : ℕ,
          (∀ n ∈ f.coeff.support.filter (fun n => n < 0), (0 : ℤ) ≤ n + (N : ℤ)) →
          negB * extendedReesAlgebra.param J ^ N ∈
            Ideal.map (algebraMap R B) q := by
        intro N hN
        have e1 : ((negB * extendedReesAlgebra.param J ^ N : B) : LaurentPolynomial R) =
            ∑ n ∈ f.coeff.support.filter fun n => n < 0,
              LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T (n + (N : ℤ)) := by
          rw [Subalgebra.coe_mul, param_pow_coe J N]
          show (∑ n ∈ f.coeff.support.filter fun n => n < 0,
              LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n) *
                LaurentPolynomial.T (N : ℤ) = _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [mul_assoc, ← LaurentPolynomial.T_add]
        have hsummem : (∑ n ∈ f.coeff.support.filter fun n => n < 0,
              algebraMap R B (f.coeff n) *
                extendedReesAlgebra.param J ^ (n + (N : ℤ)).toNat) ∈
              Ideal.map (algebraMap R B) q := by
          apply Ideal.sum_mem
          intro n hn
          have hn0 : n < 0 := (Finset.mem_filter.mp hn).2
          have ha : f.coeff n ∈ q := by
            have h1 : f.coeff n ∈ J ^ (-n).toNat := hx2 n
            have h2 : J ^ (-n).toNat ≤ J :=
              Ideal.pow_le_self
                (Nat.pos_iff_ne_zero.mp (Int.pos_iff_toNat_pos.mp (by omega)))
            exact h (h2 h1)
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
        have hsumcoe : ((∑ n ∈ f.coeff.support.filter fun n => n < 0,
              algebraMap R B (f.coeff n) *
                extendedReesAlgebra.param J ^ (n + (N : ℤ)).toNat : B) :
                  LaurentPolynomial R) =
              ∑ n ∈ f.coeff.support.filter fun n => n < 0,
                ((algebraMap R B (f.coeff n) *
                  extendedReesAlgebra.param J ^ (n + (N : ℤ)).toNat : B) :
                    LaurentPolynomial R) := by
          rw [← Subalgebra.val_apply (extendedReesAlgebra J) _, map_sum]
          exact Finset.sum_congr rfl fun n _ =>
            Subalgebra.val_apply (extendedReesAlgebra J) _
        have e2 : ((∑ n ∈ f.coeff.support.filter fun n => n < 0,
              algebraMap R B (f.coeff n) *
                extendedReesAlgebra.param J ^ (n + (N : ℤ)).toNat : B) :
                  LaurentPolynomial R) =
              ∑ n ∈ f.coeff.support.filter fun n => n < 0,
                LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T (n + (N : ℤ)) := by
          rw [hsumcoe]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnn : (0 : ℤ) ≤ n + (N : ℤ) := hN n hn
          rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
            LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            param_pow_coe J (n + (N : ℤ)).toNat,
            show ((Int.toNat (n + (N : ℤ)) : ℤ)) = n + (N : ℤ) from Int.toNat_of_nonneg hnn]
        have heq : negB * extendedReesAlgebra.param J ^ N =
            ∑ n ∈ f.coeff.support.filter fun n => n < 0,
              algebraMap R B (f.coeff n) *
                extendedReesAlgebra.param J ^ (n + (N : ℤ)).toNat :=
          Subtype.ext (e1.trans e2.symm)
        rw [heq]
        exact hsummem
      have hneg_sat : negB ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
          {extendedReesAlgebra.param J ^ i} := by
        by_cases hSN : (f.coeff.support.filter fun n => n < 0).Nonempty
        · let smin := (f.coeff.support.filter fun n => n < 0).min' hSN
          let N := (-smin).toNat
          refine le_iSup (fun i => (Ideal.map (algebraMap R B) q).colon
            {extendedReesAlgebra.param J ^ i}) N ?_
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          apply hneg_colon N
          intro n hn
          have hn' : smin ≤ n := Finset.min'_le _ n hn
          have hsmin : smin < 0 := by
            have h := Finset.min'_mem _ hSN
            simp only [Finset.mem_filter] at h
            exact h.2
          have hN : (N : ℤ) = -smin := Int.toNat_of_nonneg (by omega)
          omega
        · have hSNe : (f.coeff.support.filter fun n => n < 0) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hSN
          have hneg0 : negB = 0 := by
            apply Subtype.ext
            show negLaurent = 0
            rw [hnl, hSNe, Finset.sum_empty]
          rw [hneg0]
          exact Ideal.zero_mem _
      have hqB_sat : Ideal.map (algebraMap R B) q ≤ ⨆ i : ℕ,
          (Ideal.map (algebraMap R B) q).colon {extendedReesAlgebra.param J ^ i} := by
        intro y hy
        refine le_iSup (fun i => (Ideal.map (algebraMap R B) q).colon
          {extendedReesAlgebra.param J ^ i}) 0 ?_
        rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_zero, mul_one]
        exact hy
      have hx_eq : x = algebraMap R B (f.coeff 0) + posB + negB := by
        apply Subtype.ext
        have e : ((algebraMap R B (f.coeff 0) + posB + negB : B) : LaurentPolynomial R) =
            LaurentPolynomial.C (f.coeff 0) + posLaurent + negLaurent := by
          rw [Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_algebraMap,
            LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        rw [e, ← hxsum]
      have hsp_mem : posB ∈ Ideal.span {extendedReesAlgebra.param J} := by
        rw [hpos_eq, mul_comm (extendedReesAlgebra.param J) pos'B]
        exact Ideal.mul_mem_left _ pos'B (Ideal.mem_span_singleton_self _)
      have h0memI : algebraMap R B (f.coeff 0) ∈ Ideal.span {extendedReesAlgebra.param J} ⊔
          ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
            {extendedReesAlgebra.param J ^ i} := by
        rw [Submodule.mem_sup]
        exact ⟨0, Ideal.zero_mem _, algebraMap R B (f.coeff 0),
          hqB_sat (Ideal.mem_map_of_mem _ h0), zero_add _⟩
      have h4I : posB ∈ Ideal.span {extendedReesAlgebra.param J} ⊔
          ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
            {extendedReesAlgebra.param J ^ i} := by
        rw [Submodule.mem_sup]
        exact ⟨posB, hsp_mem, 0, Ideal.zero_mem _, add_zero _⟩
      have h5I : negB ∈ Ideal.span {extendedReesAlgebra.param J} ⊔
          ⨆ i : ℕ, (Ideal.map (algebraMap R B) q).colon
            {extendedReesAlgebra.param J ^ i} := by
        rw [Submodule.mem_sup]
        exact ⟨0, Ideal.zero_mem _, negB, hneg_sat, zero_add _⟩
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ h0memI h4I) h5I
    · intro x hx
      rw [RingHom.mem_ker]
      exact hIφ x hx
  -- the quotient equivalence
  have inj : Function.Injective (Ideal.Quotient.lift _ φ hIφ) := by
    intro u v huv
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at huv
    have hab : a - b ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, huv, sub_self]
    rw [hker] at hab
    exact Ideal.Quotient.eq.mpr hab
  have surj : Function.Surjective (Ideal.Quotient.lift _ φ hIφ) := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (algebraMap R B r), ?_⟩
    rw [Ideal.Quotient.lift_mk]
    show specialFibreHom J q h (extendedReesAlgebra.symbol J (algebraMap R B r)) = _
    rw [show extendedReesAlgebra.symbol J (algebraMap R B r) =
        algebraMap R (J.AssociatedGraded) r from (extendedReesAlgebra.symbol J).commutes r]
    exact specialFibreHom_algebraMap J q h r
  exact RingEquiv.ofBijective (Ideal.Quotient.lift _ φ hIφ) ⟨inj, surj⟩

end HodgeAtoms
