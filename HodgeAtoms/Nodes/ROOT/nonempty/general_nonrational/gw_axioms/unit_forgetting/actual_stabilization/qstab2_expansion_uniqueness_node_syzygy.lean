module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

public section

open Polynomial TensorProduct Matrix

namespace HodgeAtoms

universe u

/-- Exactness of a pair of matrices is preserved by a flat extension of scalars. -/
theorem exists_mulVec_of_flat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    [DecidableEq n] [DecidableEq k] (M : Matrix m n A) (N : Matrix k m A) (hNM : N * M = 0)
    (h : ∀ c : m → A, N *ᵥ c = 0 → ∃ d, M *ᵥ d = c) (c : m → B)
    (hc : N.map (algebraMap A B) *ᵥ c = 0) : ∃ d, M.map (algebraMap A B) *ᵥ d = c := by
  have hex : Function.Exact M.mulVecLin N.mulVecLin := by
    intro c
    constructor
    · intro hc
      exact h c hc
    · rintro ⟨d, rfl⟩
      simp [Matrix.mulVec_mulVec, hNM]
  have htens := Module.Flat.lTensor_exact B hex
  have key : ∀ {p q : Type} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
      (L : Matrix p q A) (z : B ⊗[A] (q → A)),
      TensorProduct.piScalarRight A B B p (L.mulVecLin.lTensor B z) =
        L.map (algebraMap A B) *ᵥ TensorProduct.piScalarRight A B B q z := by
    intro p q _ _ _ _ L z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, Matrix.mulVec_add]
    | tmul b w =>
      funext i
      simp only [LinearMap.lTensor_tmul, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, Algebra.smul_def (L i j)]
  have h0 : N.mulVecLin.lTensor B ((TensorProduct.piScalarRight A B B m).symm c) = 0 := by
    apply (TensorProduct.piScalarRight A B B k).injective
    rw [key, LinearEquiv.apply_symm_apply, map_zero]
    exact hc
  obtain ⟨z, hz⟩ := (htens _).mp h0
  refine ⟨TensorProduct.piScalarRight A B B n z, ?_⟩
  rw [← key, hz, LinearEquiv.apply_symm_apply]

variable {R : Type u} [CommRing R] (a b : R)

/-- The equation `u v = a b` of a node, written in the coordinates `x = u - a`, `y = v - b`
centred at the point `(a, b)`: it reads `x (y + b) + a y = 0`. -/
noncomputable def nodeSectionEquation : R[X][X] :=
  C (X - C a) * (X + C (C b)) + C (C a) * X

/-- The two coordinates centred at the section of a node form a regular sequence. -/
private theorem koszul_node (p q : R[X][X]) (h : p * X = q * C (X - C a)) :
    ∃ m : R[X][X], p = m * C (X - C a) ∧ q = m * X := by
  have h0 : q.coeff 0 * (X - C a) = 0 := by
    have := congrArg (fun r : R[X][X] => r.coeff 0) h
    simpa [Polynomial.mul_coeff_zero, -map_sub] using this.symm
  have hq0 : q.coeff 0 = 0 := (monic_X_sub_C a).mul_left_eq_zero_iff.mp h0
  obtain ⟨m, hm⟩ := Polynomial.X_dvd_iff.mpr hq0
  refine ⟨m, (monic_X (R := R[X])).isRegular.right ?_, by rw [hm, mul_comm]⟩
  change p * X = m * C (X - C a) * X
  rw [h, hm]
  ring

/-- The equation of the node has no nonzero multiple of degree zero in the second coordinate. -/
private theorem eq_zero_of_mul_nodeSectionEquation (m : R[X][X]) (r : R[X])
    (h : m * nodeSectionEquation a b = C (r * X)) : m = 0 ∧ r = 0 := by
  nontriviality R
  have hF : nodeSectionEquation a b = C X * X + C (C b * (X - C a)) := by
    unfold nodeSectionEquation
    have : (C (X - C a) : R[X][X]) + C (C a) = C X := by
      rw [← map_add, sub_add_cancel]
    rw [mul_add, ← this, map_mul]
    ring
  have hm : m = 0 := by
    by_contra hm
    have hlead : (nodeSectionEquation a b).natDegree = 1 ∧
        (nodeSectionEquation a b).leadingCoeff = X := by
      have hX : (X : R[X]) ≠ 0 := X_ne_zero
      rw [hF]
      exact ⟨natDegree_linear hX, leadingCoeff_linear hX⟩
    have hne : m.leadingCoeff * (nodeSectionEquation a b).leadingCoeff ≠ 0 := by
      rw [hlead.2]
      intro hz
      exact leadingCoeff_ne_zero.mpr hm ((monic_X (R := R)).mul_left_eq_zero_iff.mp hz)
    have hdeg := natDegree_mul' hne
    rw [h, natDegree_C, hlead.1] at hdeg
    omega
  refine ⟨hm, ?_⟩
  rw [hm, zero_mul] at h
  have hr : r * X = 0 := C_eq_zero.mp h.symm
  exact (monic_X (R := R)).mul_left_eq_zero_iff.mp hr

/-- Over a presentation `R[x][y] / (x (y + b) + a y)` of the node the four exactness
statements of the matrix factorization of the ideal `(x, y)` hold. -/
private theorem node_exact_quotient {B₀ : Type*} [CommRing B₀] (q : R[X][X] →+* B₀)
    (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {nodeSectionEquation a b}) :
    let x : B₀ := q (C (X - C a))
    let y : B₀ := q X
    let v : B₀ := q (X + C (C b))
    let α : B₀ := q (C (C a))
    x * v + α * y = 0 ∧
    (∀ c d : B₀, c * y = d * x → ∃ l m, c = l * α + m * x ∧ d = -(l * v) + m * y) ∧
    (∀ l m : B₀, l * α + m * x = 0 → -(l * v) + m * y = 0 →
      ∃ r k, l = y * r - x * k ∧ m = v * r + α * k) ∧
    (∀ s t : B₀, s * x + t * y = 0 → ∃ r k, s = y * r + v * k ∧ t = -(x * r) + α * k) := by
  intro x y v α
  have hzero : ∀ p : R[X][X], q p = 0 ↔ ∃ l, p = l * nodeSectionEquation a b := by
    intro p
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton']
    exact exists_congr fun l => eq_comm
  have hF : nodeSectionEquation a b =
      C (X - C a) * (X + C (C b)) + C (C a) * X := rfl
  have hrel : x * v + α * y = 0 := by
    change q (C (X - C a)) * q (X + C (C b)) + q (C (C a)) * q X = 0
    rw [← map_mul, ← map_mul, ← map_add, ← hF]
    exact (hzero _).mpr ⟨1, (one_mul _).symm⟩
  refine ⟨hrel, ?_, ?_, ?_⟩
  · intro c d hcd
    obtain ⟨c, rfl⟩ := hq c
    obtain ⟨d, rfl⟩ := hq d
    have h0 : q (c * X - d * C (X - C a)) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact hcd
    obtain ⟨l, hl⟩ := (hzero _).mp h0
    rw [hF] at hl
    obtain ⟨m, h1, h2⟩ := koszul_node a (c - l * C (C a)) (d + l * (X + C (C b)))
      (by linear_combination hl)
    refine ⟨q l, q m, ?_, ?_⟩
    · change q c = q l * q (C (C a)) + q m * q (C (X - C a))
      rw [← map_mul, ← map_mul, ← map_add]
      exact congrArg q (by linear_combination h1)
    · change q d = -(q l * q (X + C (C b))) + q m * q X
      rw [← map_mul, ← map_mul, ← map_neg, ← map_add]
      exact congrArg q (by linear_combination h2)
  · intro l m h1 h2
    obtain ⟨l, rfl⟩ := hq l
    obtain ⟨m, rfl⟩ := hq m
    have h1' : q (l * C (C a) + m * C (X - C a)) = 0 := by
      rw [map_add, map_mul, map_mul]
      exact h1
    have h2' : q (-(l * (X + C (C b))) + m * X) = 0 := by
      rw [map_add, map_neg, map_mul, map_mul]
      exact h2
    obtain ⟨κ, hκ⟩ := (hzero _).mp h1'
    obtain ⟨κ', hκ'⟩ := (hzero _).mp h2'
    rw [hF] at hκ hκ'
    set ρ : R[X][X] := l + κ' * C (X - C a) with hρ
    set σ : R[X][X] := m - κ' * C (C a) with hσ
    have hσρ : σ * X = ρ * (X + C (C b)) := by
      rw [hρ, hσ]
      linear_combination hκ'
    have hdiv : X * ρ.divX + C (ρ.coeff 0) = ρ := X_mul_divX_add ρ
    have h3 : (σ - ρ.divX * (X + C (C b)) - C (ρ.coeff 0)) * X = C (ρ.coeff 0 * C b) := by
      rw [map_mul]
      linear_combination hσρ - (X + C (C b)) * hdiv
    have h4 : ρ.coeff 0 * C b = 0 := by
      have := congrArg (fun r : R[X][X] => r.coeff 0) h3
      simpa only [mul_coeff_zero, coeff_X_zero, mul_zero, coeff_C_zero] using this.symm
    have h5 : σ = ρ.divX * (X + C (C b)) + C (ρ.coeff 0) := by
      have h6 : (σ - ρ.divX * (X + C (C b)) - C (ρ.coeff 0)) * X = 0 := by
        rw [h3, h4, map_zero]
      have h7 := (monic_X (R := R[X])).mul_left_eq_zero_iff.mp h6
      linear_combination h7
    have h8 : (κ - ρ.divX) * nodeSectionEquation a b = C (ρ.coeff 0 * X) := by
      have hxa : (C X : R[X][X]) = C (X - C a) + C (C a) := by
        rw [← map_add, sub_add_cancel]
      rw [hF, map_mul, hxa]
      have e1 : ρ * C (C a) + σ * C (X - C a) =
          κ * (C (X - C a) * (X + C (C b)) + C (C a) * X) := by
        rw [hρ, hσ]
        linear_combination hκ
      linear_combination -C (C a) * hdiv - e1 + C (X - C a) * h5
    obtain ⟨-, h9⟩ := eq_zero_of_mul_nodeSectionEquation a b _ _ h8
    rw [h9, map_zero, add_zero] at hdiv h5
    refine ⟨q ρ.divX, q κ', ?_, ?_⟩
    · change q l = q X * q ρ.divX - q (C (X - C a)) * q κ'
      rw [← map_mul, ← map_mul, ← map_sub]
      exact congrArg q (by linear_combination -hdiv - hρ)
    · change q m = q (X + C (C b)) * q ρ.divX + q (C (C a)) * q κ'
      rw [← map_mul, ← map_mul, ← map_add]
      exact congrArg q (by linear_combination h5 - hσ)
  · intro s t hst
    obtain ⟨s, rfl⟩ := hq s
    obtain ⟨t, rfl⟩ := hq t
    have h0 : q (s * C (X - C a) + t * X) = 0 := by
      rw [map_add, map_mul, map_mul]
      exact hst
    obtain ⟨κ, hκ⟩ := (hzero _).mp h0
    rw [hF] at hκ
    obtain ⟨m, h1, h2⟩ := koszul_node a (κ * C (C a) - t) (s - κ * (X + C (C b)))
      (by linear_combination -hκ)
    refine ⟨q m, q κ, ?_, ?_⟩
    · change q s = q X * q m + q (X + C (C b)) * q κ
      rw [← map_mul, ← map_mul, ← map_add]
      exact congrArg q (by linear_combination h2)
    · change q t = -(q (C (X - C a)) * q m) + q (C (C a)) * q κ
      rw [← map_mul, ← map_mul, ← map_neg, ← map_add]
      exact congrArg q (by linear_combination -h1)

/-- **Homomorphisms from the ideal of a section through a node.** Let `T` be flat over
a presentation `B₀` of `R[x][y] / (x (y + b) + a y)`. Then there is a homomorphism `φ₀ : (x, y) → T` with
`φ₀ x = a` and `φ₀ y = -(y + b)` such that every homomorphism `(x, y) → T` is a combination of
`φ₀` and the inclusion, and such a combination `l φ₀ + m` vanishes only if `l` lies in `(x, y)`
and `φ₀ l = -m`. -/
theorem exists_node_section_homs {B₀ T : Type*} [CommRing B₀] [CommRing T] [Algebra B₀ T]
    [Module.Flat B₀ T] (q : R[X][X] →+* B₀) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {nodeSectionEquation a b}) :
    let x : T := algebraMap B₀ T (q (C (X - C a)))
    let y : T := algebraMap B₀ T (q X)
    ∃ φ₀ : Ideal.span ({x, y} : Set T) →ₗ[T] T,
      φ₀ ⟨x, Ideal.subset_span (Set.mem_insert _ _)⟩ = algebraMap B₀ T (q (C (C a))) ∧
      φ₀ ⟨y, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩ =
          -algebraMap B₀ T (q (X + C (C b))) ∧
      (∀ φ : Ideal.span ({x, y} : Set T) →ₗ[T] T, ∃ l m : T,
        ∀ g, φ g = l * φ₀ g + m * (g : T)) ∧
      ∀ l m : T, (∀ g, l * φ₀ g + m * (g : T) = 0) →
        ∃ hl : l ∈ Ideal.span ({x, y} : Set T), φ₀ ⟨l, hl⟩ = -m := by
  intro x y
  set f : B₀ →+* T := algebraMap B₀ T with hfdef
  have hmap : (algebraMap B₀ T) = f := rfl
  obtain ⟨hrel, he1, he2, he3⟩ := node_exact_quotient a b q hq hker
  change q (C (X - C a)) * q (X + C (C b)) + q (C (C a)) * q X = 0 at hrel
  set x₀ := q (C (X - C a)) with hx₀
  set y₀ := q X with hy₀
  set v₀ := q (X + C (C b)) with hv₀
  set α₀ := q (C (C a)) with hα₀
  set v : T := f v₀ with hv
  set α : T := f α₀ with hα
  have hrelT : x * v + α * y = 0 := by
    have := congrArg f hrel
    rwa [map_add, map_mul, map_mul, map_zero] at this
  -- the three exactness statements over `T`
  have E1 : ∀ c d : T, c * y = d * x → ∃ l m, c = l * α + m * x ∧ d = -(l * v) + m * y := by
    intro c d h
    have h1 : ∀ c₀ : Fin 2 → B₀, !![y₀, -x₀] *ᵥ c₀ = 0 →
        ∃ d₀, !![α₀, x₀; -v₀, y₀] *ᵥ d₀ = c₀ := by
      intro c₀ hc₀
      have h0 := congrFun hc₀ 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      obtain ⟨l, m, h1, h2⟩ := he1 (c₀ 0) (c₀ 1) (by linear_combination h0)
      refine ⟨![l, m], ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2] <;> ring
    have h2 : !![y₀, -x₀] * !![α₀, x₀; -v₀, y₀] = 0 := by
      ext i j
      fin_cases i
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hrel
      · ring
    obtain ⟨d', hd'⟩ := exists_mulVec_of_flat (B := T) _ _ h2 h1 ![c, d] (by
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap]
      change y * c + -(x * d) = 0
      linear_combination h)
    have e0 := congrFun hd' 0
    have e1 := congrFun hd' 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap] at e0 e1
    change α * d' 0 + x * d' 1 = c at e0
    change -(v * d' 0) + y * d' 1 = d at e1
    exact ⟨d' 0, d' 1, by linear_combination -e0, by linear_combination -e1⟩
  have E2 : ∀ l m : T, l * α + m * x = 0 → -(l * v) + m * y = 0 →
      ∃ r k, l = y * r - x * k ∧ m = v * r + α * k := by
    intro l m h h'
    have h1 : ∀ c₀ : Fin 2 → B₀, !![α₀, x₀; -v₀, y₀] *ᵥ c₀ = 0 →
        ∃ d₀, !![y₀, -x₀; v₀, α₀] *ᵥ d₀ = c₀ := by
      intro c₀ hc₀
      have h0 := congrFun hc₀ 0
      have h1 := congrFun hc₀ 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      obtain ⟨r, k, e1, e2⟩ := he2 (c₀ 0) (c₀ 1) (by linear_combination h0)
        (by linear_combination h1)
      refine ⟨![r, k], ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1, e2]
      ring
    have h2 : !![α₀, x₀; -v₀, y₀] * !![y₀, -x₀; v₀, α₀] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hrel
      · ring
      · ring
      · linear_combination hrel
    obtain ⟨d', hd'⟩ := exists_mulVec_of_flat (B := T) _ _ h2 h1 ![l, m] (by
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap]
      · change α * l + x * m = 0
        linear_combination h
      · change -(v * l) + y * m = 0
        linear_combination h')
    have e0 := congrFun hd' 0
    have e1 := congrFun hd' 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap] at e0 e1
    change y * d' 0 + -(x * d' 1) = l at e0
    change v * d' 0 + α * d' 1 = m at e1
    exact ⟨d' 0, d' 1, by linear_combination -e0, by linear_combination -e1⟩
  have E3 : ∀ s t : T, s * x + t * y = 0 → ∃ r k, s = y * r + v * k ∧ t = -(x * r) + α * k := by
    intro s t h
    have h1 : ∀ c₀ : Fin 2 → B₀, !![x₀, y₀] *ᵥ c₀ = 0 →
        ∃ d₀, !![y₀, v₀; -x₀, α₀] *ᵥ d₀ = c₀ := by
      intro c₀ hc₀
      have h0 := congrFun hc₀ 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      obtain ⟨r, k, e1, e2⟩ := he3 (c₀ 0) (c₀ 1) (by linear_combination h0)
      refine ⟨![r, k], ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1, e2]
    have h2 : !![x₀, y₀] * !![y₀, v₀; -x₀, α₀] = 0 := by
      ext i j
      fin_cases i
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination hrel
    obtain ⟨d', hd'⟩ := exists_mulVec_of_flat (B := T) _ _ h2 h1 ![s, t] (by
      funext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap]
      change x * s + y * t = 0
      linear_combination h)
    have e0 := congrFun hd' 0
    have e1 := congrFun hd' 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmap] at e0 e1
    change y * d' 0 + v * d' 1 = s at e0
    change -(x * d' 0) + α * d' 1 = t at e1
    exact ⟨d' 0, d' 1, by linear_combination -e0, by linear_combination -e1⟩
  -- the homomorphisms
  set I : Ideal T := Ideal.span {x, y} with hI
  let xI : I := ⟨x, Ideal.subset_span (Set.mem_insert _ _)⟩
  let yI : I := ⟨y, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  have hrep : ∀ g : I, ∃ s t : T, (g : T) = s * x + t * y := by
    intro g
    obtain ⟨s, t, h⟩ := Ideal.mem_span_pair.mp g.2
    exact ⟨s, t, h.symm⟩
  choose s t hst using hrep
  have hwd : ∀ s₁ t₁ s₂ t₂ : T, s₁ * x + t₁ * y = s₂ * x + t₂ * y →
      s₁ * α - t₁ * v = s₂ * α - t₂ * v := by
    intro s₁ t₁ s₂ t₂ h
    obtain ⟨r, k, h1, h2⟩ := E3 (s₁ - s₂) (t₁ - t₂) (by linear_combination h)
    linear_combination α * h1 - v * h2 + r * hrelT
  let φ₀ : I →ₗ[T] T :=
    { toFun := fun g => s g * α - t g * v
      map_add' := fun g g' => by
        have h := hwd (s (g + g')) (t (g + g')) (s g + s g') (t g + t g') (by
          rw [← hst, Submodule.coe_add, hst g, hst g']
          ring)
        rw [h]
        ring
      map_smul' := fun c g => by
        have h := hwd (s (c • g)) (t (c • g)) (c * s g) (c * t g) (by
          rw [← hst, Submodule.coe_smul, smul_eq_mul, hst g]
          ring)
        rw [h, RingHom.id_apply, smul_eq_mul]
        ring }
  have hφ : ∀ (g : I) (s₁ t₁ : T), (g : T) = s₁ * x + t₁ * y → φ₀ g = s₁ * α - t₁ * v :=
    fun g s₁ t₁ h => hwd _ _ _ _ ((hst g).symm.trans h)
  have hφx : φ₀ xI = α := by
    rw [hφ xI 1 0 (by change x = 1 * x + 0 * y; ring)]
    ring
  have hφy : φ₀ yI = -v := by
    rw [hφ yI 0 1 (by change y = 0 * x + 1 * y; ring)]
    ring
  refine ⟨φ₀, hφx, hφy, fun φ => ?_, fun l m h => ?_⟩
  · have hcomm : φ xI * y = φ yI * x := by
      have h : y • xI = x • yI := Subtype.ext (mul_comm y x)
      have := congrArg φ h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    obtain ⟨l, m, h1, h2⟩ := E1 _ _ hcomm
    refine ⟨l, m, fun g => ?_⟩
    have hg : g = s g • xI + t g • yI := Subtype.ext (hst g)
    have e : φ g = s g * φ xI + t g * φ yI := by
      conv_lhs => rw [hg]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [e, h1, h2, hφ g _ _ (hst g)]
    linear_combination -m * hst g
  · have h1 := h xI
    have h2 := h yI
    rw [hφx] at h1
    rw [hφy] at h2
    obtain ⟨r, k, e1, e2⟩ := E2 l m h1 (by linear_combination h2)
    have hl : l ∈ I := by
      rw [e1, hI]
      exact Ideal.mem_span_pair.mpr ⟨-k, r, by ring⟩
    refine ⟨hl, ?_⟩
    rw [hφ ⟨l, hl⟩ (-k) r (by change l = -k * x + r * y; linear_combination e1), e2]
    ring

end HodgeAtoms
