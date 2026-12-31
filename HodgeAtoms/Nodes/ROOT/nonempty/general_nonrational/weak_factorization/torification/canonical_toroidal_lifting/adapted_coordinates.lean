module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-!
# Coordinates adapted to a point of a blow-up of a monomial ideal

Let `S` be a set of free coordinates `x i` of the algebra of a monoid `E` of exponents and let
`m i` be monomials that do not contain these coordinates. The algebra of `E` has the automorphism
that replaces `x i` by `x i + μ i * m i`. On the chart of the blow-up of a monomial ideal at one of
its generators, the constants can be chosen such that all monomials in the new coordinates are
nonzero near a given point outside the exceptional locus.
-/

public section

namespace HodgeAtoms

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {E : AddSubmonoid (n → ℤ)}
  {S : Finset n} (hS : ∀ x ∈ E, ∀ i ∈ S, 0 ≤ x i) (r : E →+ E)
  (hr : ∀ (x : E) (k : n), (r x : n → ℤ) k = if k ∈ S then 0 else (x : n → ℤ) k)
  (e : S → E) (he : ∀ i, (e i : n → ℤ) = Pi.single i.1 1)

include hS in
/-- The homomorphism with prescribed values on the free coordinates and on the rest. -/
private theorem exists_algHom_coordinates {B : Type*} [CommRing B] [Algebra K B]
    (β : AddMonoidAlgebra K E →ₐ[K] B) (u : S → B) :
    ∃ J : AddMonoidAlgebra K E →ₐ[K] B, ∀ x : E, J (AddMonoidAlgebra.single x 1) =
      (∏ i, u i ^ ((x : n → ℤ) i).toNat) * β (AddMonoidAlgebra.single (r x) 1) := by
  let g : Multiplicative E →* B :=
    { toFun := fun x => (∏ i, u i ^ ((x.toAdd : n → ℤ) i).toNat) *
        β (AddMonoidAlgebra.single (r x.toAdd) 1)
      map_one' := by
        change (∏ i : S, u i ^ (((0 : E) : n → ℤ) i).toNat) *
          β (AddMonoidAlgebra.single (r 0) 1) = 1
        rw [map_zero, Finset.prod_eq_one fun i _ => by
          rw [AddSubmonoid.coe_zero, Pi.zero_apply, Int.toNat_zero, pow_zero], one_mul]
        exact map_one β
      map_mul' := fun x y => by
        change (∏ i : S, u i ^ (((x.toAdd + y.toAdd : E) : n → ℤ) i).toNat) *
          β (AddMonoidAlgebra.single (r (x.toAdd + y.toAdd)) 1) = _
        rw [map_add, Finset.prod_congr rfl fun i _ => by
          rw [AddSubmonoid.coe_add, Pi.add_apply,
            Int.toNat_add (hS _ x.toAdd.2 i i.2) (hS _ y.toAdd.2 i i.2), pow_add],
          Finset.prod_mul_distrib, mul_mul_mul_comm, ← map_mul,
          AddMonoidAlgebra.single_mul_single, one_mul] }
  exact ⟨AddMonoidAlgebra.lift K B E g, fun x =>
    AddMonoidAlgebra.lift_of g (Multiplicative.ofAdd x)⟩

include hS hr he in
/-- An exponent is the sum of its free part and the rest. -/
private theorem sum_add_rest (x : E) : ∑ i : S, ((x : n → ℤ) i).toNat • e i + r x = x := by
  refine Subtype.ext (funext fun k => ?_)
  rw [AddSubmonoid.coe_add, AddSubmonoid.coe_finsetSum, Pi.add_apply, Finset.sum_apply, hr]
  have h1 : ∀ i : S, ((((x : n → ℤ) i).toNat • e i : E) : n → ℤ) k =
      if k = i.1 then (x : n → ℤ) i else 0 := fun i => by
    rw [AddSubmonoidClass.coe_nsmul, he, Pi.smul_apply, Pi.single_apply, ← natCast_zsmul,
      Int.toNat_of_nonneg (hS x x.2 i i.2), smul_ite, smul_zero, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, add_zero, Finset.sum_eq_single (⟨k, hk⟩ : S)]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      exact ite_eq_right fun h => hi (Subtype.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hk,
      Finset.sum_eq_zero fun i _ => ite_eq_right fun h : k = i.1 => hk (h ▸ i.2), zero_add]

include hS hr he in
/-- A monomial is the product of its coordinates. -/
private theorem prod_coordinates {B : Type*} [CommRing B] [Algebra K B]
    (β : AddMonoidAlgebra K E →ₐ[K] B) (x : E) :
    (∏ i, β (AddMonoidAlgebra.single (e i) 1) ^ ((x : n → ℤ) i).toNat) *
      β (AddMonoidAlgebra.single (r x) 1) = β (AddMonoidAlgebra.single x 1) := by
  have h : ∀ i : S, (AddMonoidAlgebra.single (e i) (1 : K)) ^ ((x : n → ℤ) i).toNat =
      AddMonoidAlgebra.of K E (Multiplicative.ofAdd (((x : n → ℤ) i).toNat • e i)) := fun i => by
    rw [AddMonoidAlgebra.single_pow, one_pow]
    rfl
  have h1 : ∏ i : S, (AddMonoidAlgebra.single (e i) (1 : K)) ^ ((x : n → ℤ) i).toNat =
      AddMonoidAlgebra.single (∑ i : S, ((x : n → ℤ) i).toNat • e i) 1 := by
    rw [Finset.prod_congr rfl fun i _ => h i, ← map_prod, ← ofAdd_sum]
    rfl
  rw [Finset.prod_congr rfl fun i _ => (map_pow β _ _).symm, ← map_prod, ← map_mul, h1,
    AddMonoidAlgebra.single_mul_single, one_mul, sum_add_rest hS r hr e he]

include hS hr he in
/-- The automorphism of the algebra of `E` that adds multiples of the monomials `m i` to the free
coordinates. -/
private theorem exists_algEquiv_shift (m : S → E) (hm : ∀ i, ∀ k ∈ S, (m i : n → ℤ) k = 0)
    (μ : S → K) :
    ∃ σ : AddMonoidAlgebra K E ≃ₐ[K] AddMonoidAlgebra K E, ∀ x : E,
      σ (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (μ i)) ^
          ((x : n → ℤ) i).toNat) * AddMonoidAlgebra.single (r x) 1 := by
  have key : ∀ μ : S → K, ∃ J : AddMonoidAlgebra K E →ₐ[K] AddMonoidAlgebra K E, ∀ x : E,
      J (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (μ i)) ^
          ((x : n → ℤ) i).toNat) * AddMonoidAlgebra.single (r x) 1 := fun μ =>
    exists_algHom_coordinates hS r (AlgHom.id K _) _
  have hfix : ∀ (μ : S → K) (J : AddMonoidAlgebra K E →ₐ[K] AddMonoidAlgebra K E), (∀ x : E,
      J (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (μ i)) ^
          ((x : n → ℤ) i).toNat) * AddMonoidAlgebra.single (r x) 1) →
      ∀ y : E, (∀ k ∈ S, (y : n → ℤ) k = 0) →
        J (AddMonoidAlgebra.single y 1) = AddMonoidAlgebra.single y 1 := by
    intro μ J hJ y hy
    have h1 : r y = y := Subtype.ext (funext fun k => by
      rw [hr]
      split_ifs with hk
      · exact (hy k hk).symm
      · rfl)
    rw [hJ, h1, Finset.prod_eq_one fun i _ => by rw [hy i i.2, Int.toNat_zero, pow_zero], one_mul]
  have hinv : ∀ (μ ν : S → K) (J J' : AddMonoidAlgebra K E →ₐ[K] AddMonoidAlgebra K E),
      (∀ i, μ i + ν i = 0) → (∀ x : E, J (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (μ i)) ^
          ((x : n → ℤ) i).toNat) * AddMonoidAlgebra.single (r x) 1) →
      (∀ x : E, J' (AddMonoidAlgebra.single x 1) =
        (∏ i, (AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (ν i)) ^
          ((x : n → ℤ) i).toNat) * AddMonoidAlgebra.single (r x) 1) →
      J'.comp J = AlgHom.id K _ := by
    intro μ ν J J' hμν hJ hJ'
    have h1 : ∀ i, J' (AddMonoidAlgebra.single (e i) 1) =
        AddMonoidAlgebra.single (e i) 1 + AddMonoidAlgebra.single (m i) (ν i) := by
      intro i
      have h2 : r (e i) = 0 := Subtype.ext (funext fun k => by
        rw [hr, he, Pi.single_apply]
        split_ifs with hk hki
        · rfl
        · exact absurd (hki ▸ i.2) hk
        · rfl)
      rw [hJ', h2, show (AddMonoidAlgebra.single (0 : E) (1 : K)) = 1 from rfl, mul_one,
        Finset.prod_eq_single i]
      · rw [he, Pi.single_eq_same, Int.toNat_one, pow_one]
      · intro k _ hk
        rw [he, Pi.single_eq_of_ne (fun h => hk (Subtype.ext h)), Int.toNat_zero, pow_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    have h3 : J' (AddMonoidAlgebra.single (r x) 1) = AddMonoidAlgebra.single (r x) 1 :=
      hfix ν J' hJ' (r x) fun k hk => by rw [hr, ite_eq_left hk]
    have h4 : ∀ i, J' (AddMonoidAlgebra.single (m i) (μ i)) =
        AddMonoidAlgebra.single (m i) (μ i) := fun i => by
      have h5 : AddMonoidAlgebra.single (m i) (μ i) =
          μ i • AddMonoidAlgebra.single (m i) (1 : K) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h5, map_smul, hfix ν J' hJ' (m i) (hm i)]
    rw [AlgHom.comp_apply, hJ, map_mul, map_prod, h3, AlgHom.id_apply]
    conv_rhs => rw [← AlgHom.id_apply (R := K) (AddMonoidAlgebra.single x (1 : K)),
      ← prod_coordinates hS r hr e he (AlgHom.id K _) x]
    refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) rfl
    rw [map_pow, map_add, h1, h4, AlgHom.id_apply, add_assoc, ← AddMonoidAlgebra.single_add,
      add_comm (ν i), hμν, AddMonoidAlgebra.single_zero, add_zero]
  obtain ⟨J, hJ⟩ := key μ
  obtain ⟨J', hJ'⟩ := key fun i => -μ i
  exact ⟨AlgEquiv.ofAlgHom J J' (hinv _ _ J' J (fun i => neg_add_cancel _) hJ' hJ)
    (hinv _ _ J J' (fun i => add_neg_cancel _) hJ hJ'), hJ⟩

/-- Let `E` be the monoid of the exponents that are nonnegative outside `U`, with weights `wt`, and
let `b j` be exponents of weight `c j`. Suppose that every coordinate outside `U` has the weight of
the product of some `b j` and a unit. Let `χ` be a homomorphism from the algebra of `E` to a domain
`C` such that all products of monomials of weights `c j` are multiples of the product of the `b j`
by elements of a subring `C₀`. Then for every point of `C` there are an automorphism `σ` of the
algebra of `E` that preserves weights and an element `h` of `C₀` that is nonzero at the point, such
that wherever `h` is nonzero, the product of the `b j` is nonzero if and only if all monomials in
the new coordinates are nonzero. -/
theorem exists_adapted_coordinates {J : Type*} [Fintype J] [DecidableEq J] (U : Set n)
    (hE : ∀ x, x ∈ E ↔ ∀ i, i ∉ U → 0 ≤ x i) (wt : (n → ℤ) →+ ℤ) (c : J → ℤ) (b : J → E)
    (hbw : ∀ j, wt (b j) = c j)
    (hU : ∀ i, i ∉ U → ∃ (j : J) (u : n → ℤ), (∀ k, k ∉ U → u k = 0) ∧
      wt (Pi.single i 1) = c j + wt u)
    {C : Type*} [CommRing C] [IsDomain C] [Algebra K C] (χ : AddMonoidAlgebra K E →ₐ[K] C)
    (hχ₀ : χ (AddMonoidAlgebra.single (∑ j, b j) 1) ≠ 0) (C₀ : Subring C)
    (hdiv : ∀ t : J → E, (∀ j, wt (t j) = c j) → ∃ y ∈ C₀,
      χ (AddMonoidAlgebra.single (∑ j, t j) 1) =
        y * χ (AddMonoidAlgebra.single (∑ j, b j) 1))
    {k : Type*} [Field k] (ev : C →+* k) :
    ∃ (σ : AddMonoidAlgebra K E ≃ₐ[K] AddMonoidAlgebra K E) (h : C), h ∈ C₀ ∧ ev h ≠ 0 ∧
      (∀ x : E, σ (AddMonoidAlgebra.single x 1) ∈
        AddMonoidAlgebra.gradeBy K (fun y : E => wt y) (wt x)) ∧
      ∀ v : Ideal C, v.IsPrime → h ∉ v →
        ((∀ x : E, χ (σ (AddMonoidAlgebra.single x 1)) ∉ v) ↔
          χ (AddMonoidAlgebra.single (∑ j, b j) 1) ∉ v) := by
  classical
  let M : E := ∑ j, b j
  let S : Finset n := Finset.univ.filter fun i => i ∉ U ∧ (M : n → ℤ) i = 0
  have hSU : ∀ i ∈ S, i ∉ U := fun i hi => (Finset.mem_filter.mp hi).2.1
  have hSM : ∀ i ∈ S, (M : n → ℤ) i = 0 := fun i hi => (Finset.mem_filter.mp hi).2.2
  have hS : ∀ x ∈ E, ∀ i ∈ S, 0 ≤ x i := fun x hx i hi => (hE x).mp hx i (hSU i hi)
  have hbS : ∀ j, ∀ i ∈ S, (b j : n → ℤ) i = 0 := by
    intro j i hi
    have h1 : ∑ j, (b j : n → ℤ) i = 0 := by
      have h2 := hSM i hi
      rwa [show (M : n → ℤ) = ∑ j, (b j : n → ℤ) from AddSubmonoid.coe_finsetSum _ _ _,
        Finset.sum_apply] at h2
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hS _ (b j).2 i hi).mp h1 j
      (Finset.mem_univ j)
  let r : E →+ E :=
    { toFun := fun x => ⟨fun k => if k ∈ S then 0 else (x : n → ℤ) k, (hE _).mpr fun i hi => by
        split_ifs
        · exact le_rfl
        · exact (hE _).mp x.2 i hi⟩
      map_zero' := Subtype.ext (funext fun k => by
        change (if k ∈ S then (0 : ℤ) else 0) = 0
        rw [ite_self])
      map_add' := fun x y => Subtype.ext (funext fun k => by
        change (if k ∈ S then (0 : ℤ) else (x : n → ℤ) k + (y : n → ℤ) k) =
          (if k ∈ S then 0 else (x : n → ℤ) k) + if k ∈ S then 0 else (y : n → ℤ) k
        split_ifs
        · rw [add_zero]
        · rfl) }
  have hr : ∀ (x : E) (k : n), (r x : n → ℤ) k = if k ∈ S then 0 else (x : n → ℤ) k :=
    fun _ _ => rfl
  let e : S → E := fun i => ⟨Pi.single i.1 1, (hE _).mpr fun k _ => by
    rw [Pi.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl⟩
  have he : ∀ i, (e i : n → ℤ) = Pi.single i.1 1 := fun _ => rfl
  choose j u hu hwu using fun i : S => hU i.1 (hSU i.1 i.2)
  let u₁ : S → E := fun i => ⟨u i, (hE _).mpr fun k hk => (hu i k hk).ge⟩
  let u₂ : S → E := fun i => ⟨-u i, (hE _).mpr fun k hk => by
    rw [Pi.neg_apply, hu i k hk, neg_zero]⟩
  have hu₁₂ : ∀ i, u₁ i + u₂ i = 0 := fun i => Subtype.ext (add_neg_cancel (u i))
  let m : S → E := fun i => b (j i) + u₁ i
  have hm : ∀ i, ∀ k ∈ S, (m i : n → ℤ) k = 0 := fun i k hk => by
    change (b (j i) : n → ℤ) k + u i k = 0
    rw [hbS _ k hk, hu i k (hSU k hk), add_zero]
  -- the quotient of the coordinate `e i` by the monomial `m i` is defined on the chart
  have hy : ∀ i, ∃ y ∈ C₀, y * χ (AddMonoidAlgebra.single (m i) 1) =
      χ (AddMonoidAlgebra.single (e i) 1) := by
    intro i
    let t : J → E := Function.update b (j i) (e i + u₂ i)
    have ht : ∀ l, wt (t l) = c l := by
      intro l
      by_cases hl : l = j i
      · subst hl
        rw [show t (j i) = e i + u₂ i from Function.update_self _ _ _]
        change wt (Pi.single i.1 1 + -u i) = _
        rw [map_add, map_neg, hwu i, add_neg_cancel_right]
      · rw [show t l = b l from Function.update_of_ne hl _ _]
        exact hbw l
    have hsum : ∑ l, t l + m i = M + e i := by
      have h1 : ∑ l, t l = e i + u₂ i + ∑ l ∈ Finset.univ.erase (j i), b l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j i)),
          show t (j i) = e i + u₂ i from Function.update_self _ _ _]
        refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
        exact Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
      have h2 : M = b (j i) + ∑ l ∈ Finset.univ.erase (j i), b l :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (j i))).symm
      calc ∑ l, t l + m i = (u₁ i + u₂ i) +
            ((b (j i) + ∑ l ∈ Finset.univ.erase (j i), b l) + e i) := by
              change _ + (b (j i) + u₁ i) = _
              rw [h1]
              abel
        _ = M + e i := by rw [hu₁₂, zero_add, ← h2]
    obtain ⟨y, hy₀, hy⟩ := hdiv t ht
    refine ⟨y, hy₀, mul_right_cancel₀ hχ₀ ?_⟩
    rw [mul_right_comm, ← hy, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, hsum, add_comm]
  choose y hy₀ hy using hy
  let μ : S → K := fun i => if ev (y i) = 0 then 1 else 0
  have hμ : ∀ i, y i + algebraMap K C (μ i) ∈ C₀ ∧ ev (y i + algebraMap K C (μ i)) ≠ 0 := by
    intro i
    by_cases h0 : ev (y i) = 0
    · have h1 : μ i = 1 := ite_eq_left h0
      rw [h1, map_one, map_add, h0, zero_add, map_one]
      exact ⟨C₀.add_mem (hy₀ i) C₀.one_mem, one_ne_zero⟩
    · have h1 : μ i = 0 := ite_eq_right h0
      rw [h1, map_zero, add_zero]
      exact ⟨hy₀ i, h0⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_shift hS r hr e he m hm μ
  refine ⟨σ, ∏ i, (y i + algebraMap K C (μ i)), C₀.prod_mem fun i _ => (hμ i).1, ?_, fun x => ?_,
    fun v hv hh => ⟨fun h => ?_, fun h x => ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hμ i).2
  · let f : E →+ ℤ := wt.comp E.subtype
    change σ (AddMonoidAlgebra.single x 1) ∈ AddMonoidAlgebra.gradeBy K f (f x)
    have h1 : f x = ∑ i : S, ((x : n → ℤ) i).toNat • f (e i) + f (r x) := by
      conv_lhs => rw [← sum_add_rest hS r hr e he x]
      rw [map_add, map_sum]
      simp only [map_nsmul]
    rw [h1, hσ]
    refine SetLike.mul_mem_graded (SetLike.prod_mem_graded _ _ _ fun i _ =>
      SetLike.pow_mem_graded _ (add_mem ?_ ?_)) ?_
    · exact AddMonoidAlgebra.single_mem_gradeBy f _ _
    · have h2 : f (e i) = f (m i) := by
        change wt (Pi.single i.1 1) = wt ((b (j i) : n → ℤ) + u i)
        rw [map_add, hbw, hwu]
      rw [h2]
      exact AddMonoidAlgebra.single_mem_gradeBy f _ _
    · exact AddMonoidAlgebra.single_mem_gradeBy f _ _
  · have h1 := h M
    rwa [hσ, Finset.prod_eq_one fun i _ => by rw [hSM i i.2, Int.toNat_zero, pow_zero], one_mul,
      show r M = M from Subtype.ext (funext fun k => by
        rw [hr]
        split_ifs with hk
        · exact (hSM k hk).symm
        · rfl)] at h1
  · have hmul : ∀ {x z : E} {N : ℕ}, x + z = N • M → χ (AddMonoidAlgebra.single x 1) ∉ v := by
      intro x z N hxz h1
      refine h (hv.mem_of_pow_mem N ?_)
      rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]
      change χ (AddMonoidAlgebra.single (N • M) 1) ∈ v
      rw [← hxz, ← one_mul (1 : K), ← AddMonoidAlgebra.single_mul_single, map_mul]
      exact v.mul_mem_right _ h1
    have hm' : ∀ i, χ (AddMonoidAlgebra.single (m i) 1) ∉ v := fun i => by
      refine hmul (z := u₂ i + ∑ l ∈ Finset.univ.erase (j i), b l) (N := 1) ?_
      have h2 : M = b (j i) + ∑ l ∈ Finset.univ.erase (j i), b l :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (j i))).symm
      calc m i + (u₂ i + ∑ l ∈ Finset.univ.erase (j i), b l) = (u₁ i + u₂ i) +
            (b (j i) + ∑ l ∈ Finset.univ.erase (j i), b l) := by
              change b (j i) + u₁ i + _ = _
              abel
        _ = 1 • M := by rw [hu₁₂, zero_add, ← h2, one_smul]
    have hrx : χ (AddMonoidAlgebra.single (r x) 1) ∉ v := by
      let N : ℕ := ∑ k, ((x : n → ℤ) k).natAbs
      have h2 : N • (M : n → ℤ) - (r x : n → ℤ) ∈ E := by
        refine (hE _).mpr fun k hk => ?_
        rw [Pi.sub_apply, Pi.smul_apply, hr, sub_nonneg]
        split_ifs with hkS
        · rw [hSM k hkS, smul_zero]
        · have h3 : 0 ≤ (M : n → ℤ) k := (hE _).mp M.2 k hk
          have h4 : (M : n → ℤ) k ≠ 0 := fun h0 =>
            hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, h0⟩)
          have h5 : ((x : n → ℤ) k).natAbs ≤ N :=
            Finset.single_le_sum (f := fun k => ((x : n → ℤ) k).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          have h6 : (x : n → ℤ) k ≤ N := by omega
          have h7 : (1 : ℤ) ≤ (M : n → ℤ) k := by omega
          rw [nsmul_eq_mul]
          exact h6.trans (le_mul_of_one_le_right (Int.natCast_nonneg N) h7)
      refine hmul (z := ⟨_, h2⟩) (N := N) (Subtype.ext ?_)
      rw [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
      exact add_sub_cancel _ _
    rw [hσ, map_mul]
    refine fun h1 => (hv.mem_or_mem h1).elim (fun h2 => ?_) hrx
    rw [map_prod] at h2
    obtain ⟨i, -, h3⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hv)).mp h2
    rw [map_pow] at h3
    have h4 := hv.mem_of_pow_mem _ h3
    have h5 : AddMonoidAlgebra.single (m i) (μ i) =
        μ i • AddMonoidAlgebra.single (m i) (1 : K) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [map_add, h5, map_smul, ← hy i, Algebra.smul_def, ← add_mul] at h4
    refine (hv.mem_or_mem h4).elim (fun h6 => hh ?_) (hm' i)
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) h6

end HodgeAtoms
