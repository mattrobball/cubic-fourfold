module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Shifting coordinates of a monoid algebra by constants

Let a monoid `P` split off free coordinates `v i`. The algebra of `P` is then a polynomial ring in
the monomials `y i` of the `v i`, and has the automorphism `y i ↦ y i + μ i`. Hence for every
homomorphism from the algebra of `P` to a ring `C`, the localization of `C` at the product of the
images of the `y i + μ i` is a base change of the algebra of the monoid in which the `v i` are
inverted.
-/

public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- The localizations of a ring at an element and of an algebra at its image form a pushout
square. -/
private theorem isPushout_of_isLocalization_away {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R R'] [Algebra R S] [Algebra R S'] [Algebra R' S']
    [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S'] (t : R)
    [IsLocalization.Away t R'] [h : IsLocalization.Away (algebraMap R S t) S'] :
    Algebra.IsPushout R R' S S' := by
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)) S' := by
    have h2 : Algebra.algebraMapSubmonoid S (Submonoid.powers t) =
        Submonoid.powers (algebraMap R S t) := Submonoid.map_powers _ t
    rw [h2]
    exact h
  exact ⟨(isLocalizedModule_iff_isBaseChange (Submonoid.powers t) R' _).mp
    (isLocalizedModule_iff_isLocalization.mpr h1)⟩

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Fintype ι]

/-- A product of powers of monomials. -/
private theorem prod_single_pow {P : AddSubmonoid M} (w : ι → P) (k : ι → ℕ) :
    ∏ i, (AddMonoidAlgebra.single (w i) (1 : K)) ^ k i =
      AddMonoidAlgebra.single (∑ i, k i • w i) 1 := by
  have h : ∀ i, (AddMonoidAlgebra.single (w i) (1 : K)) ^ k i =
      AddMonoidAlgebra.of K P (Multiplicative.ofAdd (k i • w i)) := fun i => by
    rw [AddMonoidAlgebra.single_pow, one_pow]
    rfl
  rw [Finset.prod_congr rfl fun i _ => h i, ← map_prod, ← ofAdd_sum]
  rfl

variable {P : AddSubmonoid M} (v : ι → M) (hv : ∀ i, v i ∈ P) (φ : ι → M →+ ℤ) (ρ : M →+ M)
  (hφ : ∀ x ∈ P, ∀ i, 0 ≤ φ i x) (hρ : ∀ x ∈ P, ρ x ∈ P)

include hφ in
/-- The homomorphism with prescribed values on the free coordinates and on the rest. -/
private theorem exists_lift_coordinates {B : Type*} [CommRing B] [Algebra K B]
    (β : AddMonoidAlgebra K P →ₐ[K] B) (u : ι → B) :
    ∃ J : AddMonoidAlgebra K P →ₐ[K] B, ∀ x : P, J (AddMonoidAlgebra.single x 1) =
      (∏ i, u i ^ (φ i x).toNat) * β (AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1) := by
  let g : Multiplicative P →* B :=
    { toFun := fun x => (∏ i, u i ^ (φ i x.toAdd).toNat) *
        β (AddMonoidAlgebra.single ⟨ρ x.toAdd, hρ _ x.toAdd.2⟩ 1)
      map_one' := by
        have h1 : (⟨ρ ((0 : P) : M), hρ _ (0 : P).2⟩ : P) = 0 := Subtype.ext (map_zero ρ)
        have h2 : ∀ i, (φ i ((0 : P) : M)).toNat = 0 := fun i => by
          rw [AddSubmonoid.coe_zero, map_zero, Int.toNat_zero]
        change (∏ i, u i ^ (φ i ((0 : P) : M)).toNat) *
          β (AddMonoidAlgebra.single ⟨ρ ((0 : P) : M), hρ _ (0 : P).2⟩ 1) = 1
        rw [h1, Finset.prod_eq_one fun i _ => by rw [h2, pow_zero], one_mul]
        exact map_one β
      map_mul' := fun x y => by
        have h1 : (⟨ρ ((x.toAdd + y.toAdd : P) : M), hρ _ (x.toAdd + y.toAdd).2⟩ : P) =
            ⟨ρ x.toAdd, hρ _ x.toAdd.2⟩ + ⟨ρ y.toAdd, hρ _ y.toAdd.2⟩ :=
          Subtype.ext (map_add ρ _ _)
        have h2 : ∀ i, (φ i ((x.toAdd + y.toAdd : P) : M)).toNat =
            (φ i x.toAdd).toNat + (φ i y.toAdd).toNat := fun i => by
          rw [AddSubmonoid.coe_add, map_add,
            Int.toNat_add (hφ _ x.toAdd.2 i) (hφ _ y.toAdd.2 i)]
        change (∏ i, u i ^ (φ i ((x.toAdd + y.toAdd : P) : M)).toNat) *
          β (AddMonoidAlgebra.single ⟨ρ ((x.toAdd + y.toAdd : P) : M), _⟩ 1) = _
        rw [h1, Finset.prod_congr rfl fun i _ => by rw [h2, pow_add], Finset.prod_mul_distrib,
          mul_mul_mul_comm, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul] }
  exact ⟨AddMonoidAlgebra.lift K B P g, fun x =>
    AddMonoidAlgebra.lift_of g (Multiplicative.ofAdd x)⟩

variable (hdec : ∀ x, ρ x + ∑ i, φ i x • v i = x)

include hφ hdec in
/-- A monomial is the product of its coordinates. -/
private theorem prod_mul_eq {B : Type*} [CommRing B] [Algebra K B]
    (β : AddMonoidAlgebra K P →ₐ[K] B) (x : P) :
    (∏ i, β (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) ^ (φ i x).toNat) *
      β (AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1) = β (AddMonoidAlgebra.single x 1) := by
  rw [Finset.prod_congr rfl fun i _ => (map_pow β _ _).symm, ← map_prod, ← map_mul,
    prod_single_pow, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 2
  refine Subtype.ext ?_
  rw [AddSubmonoid.coe_add, AddSubmonoid.coe_finsetSum]
  conv_rhs => rw [← hdec x]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddSubmonoidClass.coe_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (hφ x x.2 i)]

variable [DecidableEq ι] (hφv : ∀ i j, φ i (v j) = if i = j then 1 else 0)
  (hφρ : ∀ i x, φ i (ρ x) = 0) (hρv : ∀ i, ρ (v i) = 0)

include hφ hdec hφv hφρ hρv in
/-- The shifts by `μ` and by `-μ` cancel. -/
private theorem comp_shift_eq {B : Type*} [CommRing B] [Algebra K B]
    (β : AddMonoidAlgebra K P →ₐ[K] B) (μ : ι → K) (τ : AddMonoidAlgebra K P →ₐ[K]
      AddMonoidAlgebra K P) (J : AddMonoidAlgebra K P →ₐ[K] B)
    (hτ : ∀ x : P, τ (AddMonoidAlgebra.single x 1) =
      (∏ i, (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1 + algebraMap K _ (μ i)) ^ (φ i x).toNat) *
        AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1)
    (hJ : ∀ x : P, J (AddMonoidAlgebra.single x 1) =
      (∏ i, (β (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) + algebraMap K B (-μ i)) ^ (φ i x).toNat) *
        β (AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1)) : J.comp τ = β := by
  have hρρ : ∀ x, ρ (ρ x) = ρ x := fun x => by
    have h := hdec (ρ x)
    rwa [Finset.sum_eq_zero fun i _ => by rw [hφρ, zero_smul], add_zero] at h
  have h1 : ∀ i, J (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) =
      β (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) + algebraMap K B (-μ i) := by
    intro i
    have h2 : (⟨ρ (v i), hρ _ (hv i)⟩ : P) = 0 := Subtype.ext (hρv i)
    rw [hJ]
    change (∏ k, (β (AddMonoidAlgebra.single ⟨v k, hv k⟩ 1) + algebraMap K B (-μ k)) ^
      (φ k (v i)).toNat) * β (AddMonoidAlgebra.single ⟨ρ (v i), hρ _ (hv i)⟩ 1) = _
    rw [h2, show β (AddMonoidAlgebra.single 0 1) = 1 from map_one β, mul_one,
      Finset.prod_eq_single i]
    · rw [hφv, ite_eq_left rfl, Int.toNat_one, pow_one]
    · intro k _ hk
      rw [hφv, ite_eq_right hk, Int.toNat_zero, pow_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  have h3 : J (AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1) =
      β (AddMonoidAlgebra.single ⟨ρ x, hρ x x.2⟩ 1) := by
    have h4 : (⟨ρ (ρ x), hρ _ (hρ x x.2)⟩ : P) = ⟨ρ x, hρ x x.2⟩ := Subtype.ext (hρρ x)
    rw [hJ]
    change (∏ k, (β (AddMonoidAlgebra.single ⟨v k, hv k⟩ 1) + algebraMap K B (-μ k)) ^
      (φ k (ρ x)).toNat) * β (AddMonoidAlgebra.single ⟨ρ (ρ x), hρ _ (hρ x x.2)⟩ 1) = _
    rw [h4, Finset.prod_eq_one fun k _ => by rw [hφρ, Int.toNat_zero, pow_zero], one_mul]
  rw [AlgHom.comp_apply, hτ, map_mul, map_prod, h3, ← prod_mul_eq v hv φ ρ hφ hρ hdec β x]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_add, h1, AlgHom.commutes, map_neg, neg_add_cancel_right]

end HodgeAtoms

namespace HodgeAtoms

variable {K M : Type u} {ι : Type*} [Field K] [AddCommGroup M] [Fintype ι] [DecidableEq ι]

/-- Let `P` be a monoid in an abelian group with elements `v i` and coordinates `φ i`, nonnegative
on `P`, and let `ρ` be the projection killing the `v i`, which preserves `P`. Let `P'` be the monoid
of the `x` with `ρ x` in `P`, in which the `v i` are inverted. Let `ψ` be a homomorphism from the
algebra of `P` to a ring `C`, and `C'` the localization of `C` at the product of the
`ψ (y i) + μ i`, for `y i` the monomial of `v i` and constants `μ i`. Then `C'` is the base change
of `C` along the homomorphism `j` from the algebra of `P` to the algebra of `P'` that replaces
`y i` by `y i - μ i`, and the monomial of `x` in `P` goes to the product of the
`(ψ (y i) + μ i) ^ (φ i x)` and the image of the monomial of `ρ x`. -/
theorem exists_isPushout_shift (P P' : AddSubmonoid M) (hPP' : P ≤ P') (v : ι → M)
    (hv : ∀ i, v i ∈ P) (φ : ι → M →+ ℤ) (ρ : M →+ M) (hφ : ∀ x ∈ P, ∀ i, 0 ≤ φ i x)
    (hP' : ∀ x, x ∈ P' ↔ ρ x ∈ P) (hφv : ∀ i j, φ i (v j) = if i = j then 1 else 0)
    (hφρ : ∀ i x, φ i (ρ x) = 0) (hρv : ∀ i, ρ (v i) = 0)
    (hdec : ∀ x, ρ x + ∑ i, φ i x • v i = x) (μ : ι → K) {C C' : Type u} [CommRing C]
    [CommRing C'] [Algebra C C'] (ψ : AddMonoidAlgebra K P →+* C)
    [IsLocalization.Away (∏ i, (ψ (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) +
      ψ (algebraMap K _ (μ i)))) C'] :
    ∃ (j : AddMonoidAlgebra K P →ₐ[K] AddMonoidAlgebra K P') (ψ' : AddMonoidAlgebra K P' →+* C'),
      (∀ x : P, j (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single ⟨v i, hPP' (hv i)⟩ 1 + algebraMap K _ (-μ i)) ^
          (φ i x).toNat) * AddMonoidAlgebra.single ⟨ρ x, hPP' ((hP' x).mp (hPP' x.2))⟩ 1) ∧
      (∀ x : P, ψ' (AddMonoidAlgebra.single ⟨x, hPP' x.2⟩ 1) = algebraMap C C'
        ((∏ i, (ψ (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) + ψ (algebraMap K _ (μ i))) ^
          (φ i x).toNat) * ψ (AddMonoidAlgebra.single ⟨ρ x, (hP' x).mp (hPP' x.2)⟩ 1))) ∧
      IsPushout (CommRingCat.ofHom ψ) (CommRingCat.ofHom j.toRingHom)
        (CommRingCat.ofHom (algebraMap C C')) (CommRingCat.ofHom ψ') := by
  have hρ : ∀ x ∈ P, ρ x ∈ P := fun x hx => (hP' x).mp (hPP' hx)
  let incl : AddMonoidAlgebra K P →ₐ[K] AddMonoidAlgebra K P' :=
    AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion hPP')
  have hincl : ∀ x : P, incl (AddMonoidAlgebra.single x 1) =
      AddMonoidAlgebra.single (⟨x, hPP' x.2⟩ : P') 1 := fun x => by
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  let y : ι → AddMonoidAlgebra K P := fun i => AddMonoidAlgebra.single ⟨v i, hv i⟩ 1
  obtain ⟨τ, hτ⟩ := exists_lift_coordinates (P := P) φ ρ hφ hρ (AlgHom.id K _)
    fun i => y i + algebraMap K _ (μ i)
  obtain ⟨τ', hτ'⟩ := exists_lift_coordinates (P := P) φ ρ hφ hρ (AlgHom.id K _)
    fun i => y i + algebraMap K _ (-μ i)
  obtain ⟨j, hj⟩ := exists_lift_coordinates (P := P) φ ρ hφ hρ incl
    fun i => incl (y i) + algebraMap K _ (-μ i)
  have h1 : j.comp τ = incl :=
    comp_shift_eq v hv φ ρ hφ hρ hdec hφv hφρ hρv incl μ τ j hτ hj
  have h2 : τ.comp τ' = AlgHom.id K _ :=
    comp_shift_eq v hv φ ρ hφ hρ hdec hφv hφρ hρv (AlgHom.id K _) (fun i => -μ i) τ' τ hτ'
      fun x => by simpa only [neg_neg] using! hτ x
  have hinclinj : Function.Injective incl :=
    AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective hPP')
  have hjinj : Function.Injective j := by
    have h3 : j = incl.comp τ' := by rw [← h1, AlgHom.comp_assoc, h2, AlgHom.comp_id]
    rw [h3]
    exact hinclinj.comp (Function.LeftInverse.injective (g := τ) (DFunLike.congr_fun h2))
  let t : AddMonoidAlgebra K P := τ (∏ i, y i)
  have hjt : j t = ∏ i, incl (y i) := (DFunLike.congr_fun h1 _).trans (map_prod _ _ _)
  have hτy : ∀ i, τ (y i) = y i + algebraMap K _ (μ i) := by
    intro i
    have h3 : (⟨ρ (v i), hρ _ (hv i)⟩ : P) = 0 := Subtype.ext (hρv i)
    refine (hτ ⟨v i, hv i⟩).trans ?_
    change (∏ k, (y k + algebraMap K _ (μ k)) ^ (φ k (v i)).toNat) *
      AddMonoidAlgebra.single ⟨ρ (v i), hρ _ (hv i)⟩ 1 = _
    rw [h3, show (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra K P) = 1 from rfl, mul_one,
      Finset.prod_eq_single i]
    · rw [hφv, ite_eq_left rfl, Int.toNat_one, pow_one]
    · intro k _ hk
      rw [hφv, ite_eq_right hk, Int.toNat_zero, pow_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hψt : ψ t = ∏ i, (ψ (AddMonoidAlgebra.single ⟨v i, hv i⟩ 1) + ψ (algebraMap K _ (μ i))) := by
    change ψ (τ (∏ i, y i)) = _
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [hτy, map_add]
  let algj : Algebra (AddMonoidAlgebra K P) (AddMonoidAlgebra K P') := j.toRingHom.toAlgebra
  let algψ : Algebra (AddMonoidAlgebra K P) C := ψ.toAlgebra
  let algC : Algebra (AddMonoidAlgebra K P) C' := ((algebraMap C C').comp ψ).toAlgebra
  have hsum : ∀ (x : M) (k : ℕ), ρ (x + k • ∑ i, v i) = ρ x := fun x k => by
    rw [map_add, map_nsmul, map_sum, Finset.sum_eq_zero fun i _ => hρv i, smul_zero, add_zero]
  have hsumφ : ∀ (x : M) (k : ℕ) (i : ι), φ i (x + k • ∑ i, v i) = φ i x + k := fun x k i => by
    rw [map_add, map_nsmul, map_sum, Finset.sum_congr rfl fun l _ => hφv i l,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), nsmul_eq_mul, mul_one]
  -- adding a multiple of the sum of the `v i` moves `P'` into `P`
  have hmove : ∀ x ∈ P', ∃ k : ℕ, x + k • ∑ i, v i ∈ P := by
    intro x hx
    refine ⟨∑ i, (φ i x).natAbs, ?_⟩
    rw [← hdec (x + _), hsum]
    refine add_mem ((hP' x).mp hx) (sum_mem fun i _ => ?_)
    have h3 : 0 ≤ φ i x + (∑ i, (φ i x).natAbs : ℕ) := by
      have h4 : (φ i x).natAbs ≤ ∑ i, (φ i x).natAbs :=
        Finset.single_le_sum (f := fun i => (φ i x).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      lia
    rw [hsumφ, ← Int.toNat_of_nonneg h3, natCast_zsmul]
    exact nsmul_mem (hv i) _
  have hprod : ∀ k : ℕ, (∏ i, incl (y i)) ^ k =
      AddMonoidAlgebra.single (k • ∑ i, (⟨v i, hPP' (hv i)⟩ : P')) 1 := by
    intro k
    have h3 := prod_single_pow (K := K) (fun i => (⟨v i, hPP' (hv i)⟩ : P')) fun _ => 1
    rw [Finset.prod_congr rfl fun i _ => pow_one _, Finset.sum_congr rfl fun i _ => one_smul _ _]
      at h3
    rw [Finset.prod_congr rfl fun i _ => hincl _, h3, AddMonoidAlgebra.single_pow, one_pow]
  have hloc : IsLocalization.Away t (AddMonoidAlgebra K P') := by
    refine IsLocalization.Away.mk t ?_ ?_ fun a b hab => ⟨0, by rw [hjinj hab]⟩
    · change IsUnit (j t)
      rw [hjt]
      refine IsUnit.prod_univ_iff.mpr fun i => ?_
      have h3 : -v i ∈ P' := (hP' _).mpr (by rw [map_neg, hρv, neg_zero]; exact P.zero_mem)
      refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single ⟨_, h3⟩ 1) ?_
      rw [hincl, AddMonoidAlgebra.single_mul_single, one_mul]
      exact congrArg (fun x => AddMonoidAlgebra.single x (1 : K)) (Subtype.ext (add_neg_cancel _))
    · intro s
      change ∃ (n : ℕ) (a : AddMonoidAlgebra K P), s * j t ^ n = j a
      suffices h : ∃ (n : ℕ) (a : AddMonoidAlgebra K P), s * j t ^ n = incl a by
        obtain ⟨n, a, h⟩ := h
        exact ⟨n, τ a, h.trans (DFunLike.congr_fun h1 a).symm⟩
      rw [hjt]
      induction s using AddMonoidAlgebra.induction_on with
      | of x =>
        obtain ⟨k, hk⟩ := hmove x x.2
        refine ⟨k, AddMonoidAlgebra.single ⟨_, hk⟩ 1, ?_⟩
        rw [hprod, hincl]
        change AddMonoidAlgebra.single x 1 * _ = _
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        refine congrArg (fun x => AddMonoidAlgebra.single x (1 : K)) (Subtype.ext ?_)
        rw [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, AddSubmonoid.coe_finsetSum]
      | add a b ha hb =>
        obtain ⟨k, a', h3⟩ := ha
        obtain ⟨l, b', h4⟩ := hb
        refine ⟨k + l, a' * (∏ i, y i) ^ l + b' * (∏ i, y i) ^ k, ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, map_prod, ← h3, ← h4]
        ring
      | smul c a ha =>
        obtain ⟨k, a', h3⟩ := ha
        exact ⟨k, c • a', by rw [smul_mul_assoc, h3, map_smul]⟩
  have hC' : IsLocalization.Away (algebraMap (AddMonoidAlgebra K P) C t) C' := by
    change IsLocalization.Away (ψ t) C'
    rw [hψt]
    infer_instance
  have hunit : IsUnit (((algebraMap C C').comp ψ) t) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap (AddMonoidAlgebra K P) C t)
  let ψ' : AddMonoidAlgebra K P' →+* C' := IsLocalization.Away.lift t hunit
  have hψ' : ∀ a, ψ' (j a) = algebraMap C C' (ψ a) := fun a =>
    IsLocalization.Away.lift_eq t hunit a
  let algψ' : Algebra (AddMonoidAlgebra K P') C' := ψ'.toAlgebra
  have t1 : IsScalarTower (AddMonoidAlgebra K P) (AddMonoidAlgebra K P') C' :=
    IsScalarTower.of_algebraMap_eq fun a => (hψ' a).symm
  have t2 : IsScalarTower (AddMonoidAlgebra K P) C C' := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨j, ψ', fun x => ?_, fun x => ?_, ?_⟩
  · rw [hj, hincl, Finset.prod_congr rfl fun i _ => by rw [hincl]]
  · rw [← hincl x, ← h1, AlgHom.comp_apply, hψ', hτ, map_mul, map_prod]
    refine congrArg _ (congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_))
    rw [map_pow, map_add]
  · have h3 : Algebra.IsPushout (AddMonoidAlgebra K P) (AddMonoidAlgebra K P') C C' :=
      isPushout_of_isLocalization_away t
    exact (CommRingCat.isPushout_of_isPushout (AddMonoidAlgebra K P) (AddMonoidAlgebra K P') C
      C').flip

end HodgeAtoms
