module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra.saturation_special_fibre
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.Flat.TorsionFree

/-!
# The saturated quotient is flat over the affine line

For ideals `J ≤ q` of a commutative ring `R`, let `B = R[t, J t⁻¹]` be the extended Rees
algebra of `J` (project convention: `t` is the parameter with special fibre `t = 0`), let `qB`
be the extension of `q` to `B` and let `qB : t^∞ := ⨆ i, qB.colon {t^i}` be its `t`-saturation.
This file proves that `B ⧸ qB : t^∞` is flat as a module over `k[t]` for every field `k` over
which `R` is an algebra.

The proof is elementary. Every coefficient of an element of the saturation lies in `q`
(`coeff_mem_of_mem_saturation`), and conversely an element of `B` all of whose coefficients lie
in `q` becomes, after multiplication by a high enough power of `t`, a sum of monomials `c·T^i`
with `c ∈ q` and `i ≥ 0`, so it lies in the saturation (`mem_saturation_of_coeff_mem`). Hence
the coefficientwise quotient map `B → LaurentPolynomial (R ⧸ q)` has kernel exactly the
saturation, so the quotient embeds in `LaurentPolynomial (R ⧸ q)`. A nonzero polynomial of
`k[t]` either is a unit multiple of `t` (regular by the landed
`param_mem_of_param_mul_mem_saturation`) or maps to a Laurent polynomial whose top coefficient
is a unit of `R ⧸ q`, which kills nothing nonzero
(`eq_zero_of_mul_eq_zero_of_isUnit_top_coeff`). So every nonzero polynomial of `k[t]` is
regular on the quotient: it is `k[t]`-torsion-free, and `k[t]` is a Bezout domain, hence the
quotient is flat (`Module.Flat.of_isBezout`).

This is the flatness-over-`𝔸¹` step of the strict transform of a closed subscheme on a Rees
chart of a deformation to the normal cone (OPEN A of `moving_pullback_self_intersection`): the
closure of the inverse image of `V(q)` is `Spec (B ⧸ qB : t^∞)`, and its flatness over the
parameter line is proved here. No Noetherian hypothesis is needed.
-/

public noncomputable section

open LaurentPolynomial

namespace HodgeAtoms

universe u v

variable {R : Type u} [CommRing R] {k : Type v} [Field k] [Algebra k R]

/-- The coefficientwise quotient map on Laurent polynomials into `R ⧸ q`, precomposed with the
nameless inclusion of the extended Rees algebra in `LaurentPolynomial R`. -/
noncomputable def quotientSaturationHom (J q : Ideal R) :
    extendedReesAlgebra J →+* LaurentPolynomial (R ⧸ q) :=
  (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk q)).comp
    (extendedReesAlgebra J).val.toRingHom

section SaturationFlatness

variable (J q : Ideal R)

/-! ### Monomial decompositions -/

/-- A Laurent polynomial over a commutative ring with a unit top coefficient is not a zero
divisor. -/
theorem eq_zero_of_mul_eq_zero_of_isUnit_top_coeff {A : Type*} [CommRing A]
    {f g : LaurentPolynomial A} (hf : f ≠ 0)
    (hunit : IsUnit (f.coeff (f.coeff.support.max'
      (Finsupp.support_nonempty_iff.mpr
        (fun h => hf (AddMonoidAlgebra.coeff_eq_zero.mp h))))))
    (hfg : f * g = 0) : g = 0 := by
  classical
  by_contra hg0
  have hnonempty_f : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hf (AddMonoidAlgebra.coeff_eq_zero.mp h))
  have hnonempty_g : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hg0 (AddMonoidAlgebra.coeff_eq_zero.mp h))
  set L := f.coeff.support.max' hnonempty_f with hLdef
  set M := g.coeff.support.max' hnonempty_g with hMdef
  have hL : ∀ i ∈ f.coeff.support, i ≤ L := fun i hi => Finset.le_max' _ i hi
  have hM : ∀ j ∈ g.coeff.support, j ≤ M := fun j hj => Finset.le_max' _ j hj
  have hcoeff0 : (f * g).coeff (L + M) =
      ∑ i ∈ f.coeff.support, ∑ j ∈ g.coeff.support,
        (if i + j = L + M then f.coeff i * g.coeff j else 0) := by
    rw [AddMonoidAlgebra.coeff_mul]
    rfl
  have hsum : ∑ i ∈ f.coeff.support, ∑ j ∈ g.coeff.support,
        (if i + j = L + M then f.coeff i * g.coeff j else 0) = f.coeff L * g.coeff M := by
    rw [Finset.sum_eq_single L]
    · rw [Finset.sum_eq_single M]
      · simp
      · intro b hb hne
        rw [ite_eq_right (by omega : ¬ L + b = L + M)]
      · intro hm
        exact absurd (Finset.max'_mem _ _) hm
    · intro b hb hne
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right (show ¬ (b + j = L + M) from by
        intro hcons
        have hbL := hL b hb
        have hjM := hM j hj
        omega)]
    · intro hm
      exact absurd (Finset.max'_mem _ _) hm
  have h0 : (f * g).coeff (L + M) = 0 := by rw [hfg]; simp
  rw [hcoeff0, hsum] at h0
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have hgM : g.coeff M = v * (f.coeff L * g.coeff M) := by
    rw [← mul_assoc, mul_comm v (f.coeff L), hv, one_mul]
  rw [h0, mul_zero] at hgM
  exact (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)) hgM

/-- A nonzero polynomial with a unit in some coefficient maps under `toLaurent` to a Laurent
polynomial with a unit top coefficient; hence it is not a zero divisor. -/
theorem laurent_regular_of_poly_ne_zero (q : Ideal R) (hq : q ≠ ⊤) {p : Polynomial k}
    (hp : p ≠ 0) (g : LaurentPolynomial (R ⧸ q))
    (hfg : Polynomial.toLaurent
        (p.map (RingHom.comp (Ideal.Quotient.mk q) (algebraMap k R))) * g = 0) :
    g = 0 := by
  classical
  set f' : k →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap k R) with hf'
  set p' : Polynomial (R ⧸ q) := p.map f' with hp'
  have hplead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hu : IsUnit p.leadingCoeff := isUnit_iff_ne_zero.mpr hplead
  have f'u : IsUnit (f' p.leadingCoeff) := hu.map f'
  haveI : Nontrivial (R ⧸ q) := by
    refine ⟨0, 1, ?_⟩
    intro h01
    apply hq
    rw [Ideal.eq_top_iff_one]
    have h1 : Ideal.Quotient.mk q 1 = 0 := by rw [map_one]; exact h01.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hp'0 : p' ≠ 0 := by
    intro h
    have h1 : f' p.leadingCoeff = 0 := by
      have h2 := congrArg Polynomial.leadingCoeff h
      rwa [hp', Polynomial.leadingCoeff_map, Polynomial.leadingCoeff_zero] at h2
    obtain ⟨v, hv⟩ := f'u.exists_right_inv
    have h3 : v * f' p.leadingCoeff = 1 := by rw [mul_comm, hv]
    rw [h1, mul_zero] at h3
    -- `R ⧸ q` is trivial, contradicting `q ≠ ⊤`
    have hz : ∀ x : R ⧸ q, x = 0 := fun x => by
      have h5 : x = 1 * x := (one_mul x).symm
      rw [← h3, zero_mul] at h5
      exact h5
    exact hq (Ideal.Quotient.subsingleton_iff.mp ⟨fun x y => (hz x).trans (hz y).symm⟩)
  have hF0 : Polynomial.toLaurent p' ≠ 0 := by
    intro h
    apply hp'0
    ext n
    have h2 : (Polynomial.toLaurent p').coeff (n : ℤ) = 0 := by rw [h]; simp
    rwa [LaurentPolynomial.coeff_toLaurent_natCast] at h2
  apply eq_zero_of_mul_eq_zero_of_isUnit_top_coeff hF0 _ hfg
  set F := Polynomial.toLaurent p' with hFdef
  have hsupp : F.coeff.support = p'.support.map Nat.castEmbedding :=
    LaurentPolynomial.support_coeff_toLaurent _
  have hnonempty : F.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hF0 (AddMonoidAlgebra.coeff_eq_zero.mp h))
  have hmaxL : F.coeff.support.max' hnonempty = ((p'.natDegree : ℤ)) := by
    apply le_antisymm
    · apply Finset.max'_le
      intro m hm
      rw [hsupp] at hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hm
      have h1 := Polynomial.le_natDegree_of_mem_supp n hn
      rw [Nat.castEmbedding_apply]
      exact_mod_cast h1
    · apply Finset.le_max'
      rw [hsupp]
      apply Finset.mem_map.mpr
      exact ⟨p'.natDegree, Polynomial.natDegree_mem_support_of_ne_zero hp'0, rfl⟩
  rw [hmaxL]
  have hcoeff : F.coeff ((p'.natDegree : ℤ)) = p'.leadingCoeff := by
    rw [hFdef, LaurentPolynomial.coeff_toLaurent_natCast, Polynomial.coeff_natDegree]
  rw [hcoeff, hp', Polynomial.leadingCoeff_map]
  exact f'u

/-! ### The coefficients characterization of the saturation -/

/-- An element of `B` all of whose coefficients lie in `q` lies in the `t`-saturation of `qB`:
multiplying by a large enough power of `t` clears the negative degrees, and the resulting
element is a sum of monomials with non-negative exponents and coefficients in `q`. -/
theorem mem_saturation_of_coeff_mem (x : extendedReesAlgebra J)
    (hx : ∀ m : ℤ, (x : LaurentPolynomial R).coeff m ∈ q) :
    x ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i} := by
  classical
  set t := extendedReesAlgebra.param J with ht
  by_cases hx0 : (x : LaurentPolynomial R) = 0
  · have h0 : x = 0 := Subtype.ext hx0
    rw [h0]; exact zero_mem _
  have hsupp : (x : LaurentPolynomial R).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => hx0 (AddMonoidAlgebra.coeff_eq_zero.mp h))
  set j : ℤ := (x : LaurentPolynomial R).coeff.support.min' hsupp with hj
  have hjmin : ∀ m : ℤ, m < j → (x : LaurentPolynomial R).coeff m = 0 := by
    intro m hm
    by_contra hcoeff
    have hmem : m ∈ (x : LaurentPolynomial R).coeff.support :=
      Finsupp.mem_support_iff.mpr hcoeff
    exact absurd (Finset.min'_le _ _ hmem) (by omega)
  set N : ℕ := (max (-j) 0).toNat with hN
  have hNj : -j ≤ (N : ℤ) := by
    rw [hN, Int.toNat_of_nonneg (le_max_right _ _)]
    exact le_max_left _ _
  set c : extendedReesAlgebra J := x * t ^ N with hc
  have hct : (c : LaurentPolynomial R) =
      (x : LaurentPolynomial R) * LaurentPolynomial.T (N : ℤ) := by
    rw [hc, Subalgebra.coe_mul, param_pow_coe J N]
  have hc0 : ∀ m : ℤ, m < 0 → (c : LaurentPolynomial R).coeff m = 0 := by
    intro m hm
    rw [hct, LaurentPolynomial.coeff_mul_T]
    rw [hjmin _ (by have := hNj; omega)]
  have hcq : ∀ m : ℤ, (c : LaurentPolynomial R).coeff m ∈ q := by
    intro m
    rw [hct, LaurentPolynomial.coeff_mul_T]
    by_cases h0 : m - (N : ℤ) < j
    · rw [hjmin _ h0]; exact Ideal.zero_mem _
    · exact hx _
  have hcB : c ∈ Ideal.map (algebraMap R (extendedReesAlgebra J)) q := by
    have hy0 : ∀ m : ℤ, m < 0 → (c : LaurentPolynomial R).coeff m = 0 := hc0
    have hyq : ∀ m : ℤ, (c : LaurentPolynomial R).coeff m ∈ q := hcq
    -- decomposition of `c` as a sum of monomials with non-negative exponents
    have hsupp0 : ∀ ℓ ∈ (c : LaurentPolynomial R).coeff.support, (0 : ℤ) ≤ ℓ := by
      intro ℓ hℓ
      by_contra hneg
      rw [not_le] at hneg
      exact Finsupp.mem_support_iff.mp hℓ (hc0 ℓ hneg)
    have hyQ : (c : LaurentPolynomial R) =
        ∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
          LaurentPolynomial.C ((c : LaurentPolynomial R).coeff ℓ) * LaurentPolynomial.T ℓ := by
      ext m
      rw [AddMonoidAlgebra.coeff_sum]
      have happ : (∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
          (LaurentPolynomial.C ((c : LaurentPolynomial R).coeff ℓ) *
            LaurentPolynomial.T ℓ).coeff) m =
        ∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
          (LaurentPolynomial.C ((c : LaurentPolynomial R).coeff ℓ) *
            LaurentPolynomial.T ℓ).coeff m := by
        simp
      rw [happ, Finset.sum_eq_single m]
      · rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_left rfl]
      · intro b _ hb
        rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_right hb]
      · intro hm
        rw [LaurentPolynomial.coeff_C_mul_T, ite_eq_left rfl,
          Finsupp.notMem_support_iff.mp hm]
    have hsum : c = ∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
        algebraMap R (extendedReesAlgebra J) ((c : LaurentPolynomial R).coeff ℓ) *
          t ^ ℓ.toNat := by
      apply Subtype.ext
      have h1 : ((∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
            algebraMap R (extendedReesAlgebra J) ((c : LaurentPolynomial R).coeff ℓ) *
              t ^ ℓ.toNat : extendedReesAlgebra J) : LaurentPolynomial R) =
          ∑ ℓ ∈ (c : LaurentPolynomial R).coeff.support,
            LaurentPolynomial.C ((c : LaurentPolynomial R).coeff ℓ) *
              LaurentPolynomial.T ℓ := by
        simp only [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓ0 := hsupp0 ℓ hℓ
        have hpow : ((t ^ ℓ.toNat : extendedReesAlgebra J) : LaurentPolynomial R) =
            LaurentPolynomial.T ℓ := by
          rw [param_pow_coe J, Int.toNat_of_nonneg hℓ0]
        have hcoe1 : ((algebraMap R (extendedReesAlgebra J)
              ((c : LaurentPolynomial R).coeff ℓ) : extendedReesAlgebra J) :
            LaurentPolynomial R) =
            LaurentPolynomial.C ((c : LaurentPolynomial R).coeff ℓ) := by
          rw [Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply]
          rw [Algebra.algebraMap_self, RingHom.id_apply]
        rw [Subalgebra.coe_mul, hpow, hcoe1]
      rw [h1]
      exact hyQ
    rw [hsum]
    exact Ideal.sum_mem _ fun ℓ _ =>
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hyq ℓ))
  apply le_iSup (fun i => (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i}) N
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact hcB

/-- The coefficients of an element of the `t`-saturation of `qB` lie in `q`. -/
theorem coeff_mem_of_mem_saturation (m : ℤ) {x : extendedReesAlgebra J}
    (hx : x ∈ ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i}) :
    (x : LaurentPolynomial R).coeff m ∈ q := by
  classical
  set t := extendedReesAlgebra.param J with ht
  have hMono : Monotone fun i => (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i} := by
    intro i j hij
    show (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon {t ^ i} ≤
      (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon {t ^ j}
    intro z hz
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz ⊢
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, (Nat.add_sub_cancel' hij).symm⟩
    rw [show z * t ^ (i + k) = t ^ k * (z * t ^ i) by rw [pow_add]; ring]
    have h := Submodule.smul_mem (Ideal.map (algebraMap R (extendedReesAlgebra J)) q) (t ^ k) hz
    rwa [smul_eq_mul] at h
  have hDir : Directed (· ≤ ·) fun i =>
      (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon {t ^ i} :=
    fun i j => ⟨max i j, hMono (le_max_left _ _), hMono (le_max_right _ _)⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hDir).mp hx
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hi
  have hparam : ((t ^ i : extendedReesAlgebra J) : LaurentPolynomial R) =
      LaurentPolynomial.T (i : ℤ) := param_pow_coe J i
  have hcoeff : (x * t ^ i : LaurentPolynomial R).coeff ((m : ℤ) + (i : ℤ)) =
      (x : LaurentPolynomial R).coeff m := by
    show ((x : LaurentPolynomial R) * ((t ^ i : extendedReesAlgebra J) : LaurentPolynomial R)).coeff
        ((m : ℤ) + (i : ℤ)) = (x : LaurentPolynomial R).coeff m
    rw [hparam, LaurentPolynomial.coeff_mul_T]
    have hsub : (m : ℤ) + (i : ℤ) - (i : ℤ) = m := by omega
    rw [hsub]
  exact hcoeff ▸ coeff_mem_of_mem_map_algebraMap J q ((m : ℤ) + (i : ℤ)) hi

/-- The kernel of the coefficientwise quotient map is the saturation. -/
theorem ker_quotientSaturationHom :
    RingHom.ker (quotientSaturationHom J q) =
      ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    apply mem_saturation_of_coeff_mem J q x
    intro m
    have h2 : (quotientSaturationHom J q x).coeff m =
        Ideal.Quotient.mk q ((x : LaurentPolynomial R).coeff m) := by
      simp [quotientSaturationHom, RingHom.comp_apply,
        AddMonoidAlgebra.coeff_mapRingHom]
    rw [hx] at h2
    have h3 : (0 : LaurentPolynomial (R ⧸ q)).coeff m = 0 := by simp
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h2.symm.trans h3)
  · intro x hx
    rw [RingHom.mem_ker]
    ext m
    show (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk q) (x : LaurentPolynomial R)).coeff m =
      (0 : LaurentPolynomial (R ⧸ q)).coeff m
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (coeff_mem_of_mem_saturation J q m hx)

/-- The induced map from the saturated quotient to Laurent polynomials over `R ⧸ q` is
injective. -/
theorem satLaurent_injective :
    Function.Injective (Ideal.Quotient.lift
      (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i})
      (quotientSaturationHom J q)
      (fun a ha => by
        rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha)) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk] at hab
  have h1 : x - y ∈ RingHom.ker (quotientSaturationHom J q) := by
    rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [ker_quotientSaturationHom, ← Ideal.Quotient.eq] at h1
  exact h1

end SaturationFlatness

/-! ### The `Polynomial k`-algebra structure on the saturated quotient -/

/-- The ring map from the affine line: `X` maps to the class of the deformation parameter `t`
and a constant `c ∈ k` maps to the class of `C (algebraMap k R c)`. Constructed with
`Polynomial.eval₂RingHom` so no `k`-algebra structure is needed on the extended Rees algebra. -/
noncomputable def satLineHom (J q : Ideal R) : Polynomial k →+* (extendedReesAlgebra J ⧸
    ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
      {extendedReesAlgebra.param J ^ i}) :=
  Polynomial.eval₂RingHom
    ((Ideal.Quotient.mk _).comp ((algebraMap R (extendedReesAlgebra J)).comp (algebraMap k R)))
    (Ideal.Quotient.mk _ (extendedReesAlgebra.param J))

/-- The `Polynomial k`-algebra structure on the saturated quotient: `X` acts as the class of
the parameter `t`. -/
noncomputable instance satLineAlgebra (J q : Ideal R) : Algebra (Polynomial k)
    (extendedReesAlgebra J ⧸
      ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i}) where
  algebraMap := satLineHom J q
  smul p s := satLineHom J q p * s
  commutes' _ s := mul_comm _ s
  smul_def' _ _ := rfl

/-- The image of `satLineHom p` in `LaurentPolynomial (R ⧸ q)` under the injective comparison
embedding is `toLaurent` of `p` mapped by the coefficient reduction. -/
theorem satLineHom_lift (J q : Ideal R) (p : Polynomial k) :
    (Ideal.Quotient.lift
        (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i})
        (quotientSaturationHom J q)
        (fun a ha => by rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha))
        (satLineHom J q p) =
      Polynomial.toLaurent (p.map (RingHom.comp (Ideal.Quotient.mk q) (algebraMap k R))) := by
  classical
  set f' : k →+* R ⧸ q := (Ideal.Quotient.mk q).comp (algebraMap k R) with hf'
  have hC : ∀ c : k,
      (Ideal.Quotient.lift
        (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i})
        (quotientSaturationHom J q)
        (fun a ha => by rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha))
        (satLineHom J q (Polynomial.C c)) =
      Polynomial.toLaurent (Polynomial.map f' (Polynomial.C c)) := by
    intro c
    rw [Polynomial.map_C, Polynomial.toLaurent_C]
    have h2 : satLineHom J q (Polynomial.C c) =
        ((Ideal.Quotient.mk _).comp
          ((algebraMap R (extendedReesAlgebra J)).comp (algebraMap k R))) c := by
      simp only [satLineHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [h2, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    simp only [hf', RingHom.comp_apply]
    unfold quotientSaturationHom
    rw [RingHom.comp_apply]
    have h3 : (extendedReesAlgebra J).val.toRingHom
        (algebraMap R (extendedReesAlgebra J) (algebraMap k R c)) =
        LaurentPolynomial.C (algebraMap k R c) := by
      have e : (extendedReesAlgebra J).val.toRingHom
          (algebraMap R (extendedReesAlgebra J) (algebraMap k R c)) =
          ((algebraMap R (extendedReesAlgebra J) (algebraMap k R c)) :
            LaurentPolynomial R) := rfl
      rw [e, Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [h3]
    ext n
    by_cases hn : n = 0
    · subst hn
      simp [AddMonoidAlgebra.coeff_mapRingHom]
    · rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.C_apply,
        LaurentPolynomial.C_apply, ite_eq_right hn, ite_eq_right hn]
      exact map_zero _
  have hX :
      (Ideal.Quotient.lift
        (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i})
        (quotientSaturationHom J q)
        (fun a ha => by rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha))
        (satLineHom J q (Polynomial.X : Polynomial k)) =
      Polynomial.toLaurent (Polynomial.map f' Polynomial.X) := by
    rw [Polynomial.map_X, Polynomial.toLaurent_X]
    have h2 : satLineHom J q (Polynomial.X : Polynomial k) =
        Ideal.Quotient.mk _ (extendedReesAlgebra.param J) := by
      unfold satLineHom
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [h2, Ideal.Quotient.lift_mk]
    unfold quotientSaturationHom
    rw [RingHom.comp_apply]
    have h4 : (extendedReesAlgebra J).val.toRingHom (extendedReesAlgebra.param J) =
        LaurentPolynomial.T 1 := by
      have e : (extendedReesAlgebra J).val.toRingHom (extendedReesAlgebra.param J) =
          ((extendedReesAlgebra.param J) : LaurentPolynomial R) := rfl
      rw [e, extendedReesAlgebra.param_coe]
    rw [h4]
    ext n
    by_cases hn : (1 : ℤ) = n
    · subst hn
      simp [AddMonoidAlgebra.coeff_mapRingHom]
    · rw [AddMonoidAlgebra.coeff_mapRingHom, LaurentPolynomial.T_apply,
        LaurentPolynomial.T_apply, ite_eq_right hn, ite_eq_right hn]
      exact map_zero _
  have h1 : (Ideal.Quotient.lift
        (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i})
        (quotientSaturationHom J q)
        (fun a ha => by rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha)).comp
        (satLineHom J q) =
      Polynomial.toLaurent.comp (Polynomial.mapRingHom f') := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      rw [RingHom.comp_apply, RingHom.comp_apply]
      exact hC c
    · rw [RingHom.comp_apply, RingHom.comp_apply]
      exact hX
  exact DFunLike.congr_fun h1 p

/-- The saturated quotient `B ⧸ qB : t^∞` is torsion-free as a module over the affine line. -/
theorem satLine_isTorsionFree (J q : Ideal R) :
    Module.IsTorsionFree (Polynomial k) (extendedReesAlgebra J ⧸
      ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i}) := by
  classical
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro p s hs
  rcases eq_or_ne p 0 with rfl | hp
  · exact Or.inl rfl
  · right
    by_cases hq : q = ⊤
    · -- `q = ⊤`: the quotient is trivial
      have hqB : Ideal.map (algebraMap R (extendedReesAlgebra J)) q = ⊤ := by
        rw [hq]; exact Ideal.map_top _
      have hmem : ∀ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i} = ⊤ := by
        intro i
        rw [hqB]
        ext x
        simp only [Submodule.mem_top, iff_true]
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact Submodule.mem_top
      have hsatt : (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i}) = ⊤ := by
        rw [show (fun i : ℕ => (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
              {extendedReesAlgebra.param J ^ i}) = fun _ : ℕ => ⊤ from funext hmem, iSup_const]
      haveI : Subsingleton (extendedReesAlgebra J ⧸
          ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
            {extendedReesAlgebra.param J ^ i}) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq, hsatt]
        exact Submodule.mem_top
      exact Subsingleton.elim _ _
    · -- `q ≠ ⊤`: reduce to the Laurent embedding
      rw [Algebra.smul_def] at hs
      set lift := Ideal.Quotient.lift
        (⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i})
        (quotientSaturationHom J q)
        (fun a ha => by rw [← RingHom.mem_ker, ker_quotientSaturationHom]; exact ha)
      have hlift : Function.Injective lift := satLaurent_injective J q
      have halg : (algebraMap (Polynomial k)
          (extendedReesAlgebra J ⧸
            ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
              {extendedReesAlgebra.param J ^ i})) = satLineHom J q := rfl
      have hzero : lift (satLineHom J q p) * lift s = 0 := by
        have h := congrArg lift hs
        rw [map_mul, map_zero] at h
        rwa [halg] at h
      rw [satLineHom_lift J q p] at hzero
      have hreg := laurent_regular_of_poly_ne_zero q hq hp (lift s) hzero
      exact hlift (by rw [hreg]; simp)

/-- **Flatness of the saturation over the affine line.** For ideals `J ≤ q` of a commutative
ring `R` and a field `k` over which `R` is an algebra, the `t`-saturation of `qB` in the
extended Rees algebra `B = R[t, J t⁻¹]`, taken as a module over `k[t]` via `X ↦ t`, is flat.

This is the flatness-over-`𝔸¹` input for the strict transform of a closed subscheme on a Rees
chart of a deformation to the normal cone (OPEN A of `moving_pullback_self_intersection`). -/
theorem saturation_flat_over_line (J q : Ideal R) :
    Module.Flat (Polynomial k) (extendedReesAlgebra J ⧸
      ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
        {extendedReesAlgebra.param J ^ i}) := by
  haveI : Module.IsTorsionFree (Polynomial k)
      (extendedReesAlgebra J ⧸
        ⨆ i : ℕ, (Ideal.map (algebraMap R (extendedReesAlgebra J)) q).colon
          {extendedReesAlgebra.param J ^ i}) := satLine_isTorsionFree J q
  infer_instance

end HodgeAtoms
