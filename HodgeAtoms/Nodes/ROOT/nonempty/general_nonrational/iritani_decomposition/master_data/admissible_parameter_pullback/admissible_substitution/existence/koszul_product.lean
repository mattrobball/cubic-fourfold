module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorProduct.Associator

public section

open scoped TensorProduct
open LinearMap (BilinForm)

namespace HodgeAtoms

/-- A finite basis with a parity on its labels gives the parity decomposition of the space: the
piece of parity `p` consists of the vectors whose coordinates of other parity vanish. -/
theorem basisParityDecomposition_exists {V L : Type*} [AddCommGroup V] [Module ℂ V] [Fintype L]
    (φ : Module.Basis L ℂ V) (par : L → ZMod 2) :
    ∃ (𝒱 : ZMod 2 → Submodule ℂ V) (_ : DirectSum.Decomposition 𝒱),
      (∀ l, φ l ∈ 𝒱 (par l)) ∧
        ∀ p x, x ∈ 𝒱 p → ∀ l, φ.repr x l ≠ 0 → par l = p := by
  classical
  let 𝒱 (p : ZMod 2) : Submodule ℂ V :=
    { carrier := {x | ∀ l, φ.repr x l ≠ 0 → par l = p}
      add_mem' := fun {x y} hx hy l h => by
        by_cases hx0 : φ.repr x l = 0
        · refine hy l fun hy0 => h ?_
          rw [map_add, Finsupp.add_apply, hx0, hy0, add_zero]
        · exact hx l hx0
      zero_mem' := fun l h => absurd (by rw [map_zero, Finsupp.zero_apply]) h
      smul_mem' := fun c x hx l h => hx l fun h0 => h (by
        rw [map_smul, Finsupp.smul_apply, h0, smul_zero]) }
  have hφ (l : L) : φ l ∈ 𝒱 (par l) := fun k hk => by
    rw [φ.repr_self, Finsupp.single_apply] at hk
    by_cases h : l = k
    · rw [h]
    · rw [ite_eq_right h] at hk
      exact absurd rfl hk
  have hcast : ∀ {p q : ZMod 2} (_ : p = q) (v : V) (h₁ : v ∈ 𝒱 p) (h₂ : v ∈ 𝒱 q),
      DirectSum.of (fun p => 𝒱 p) p ⟨v, h₁⟩ = DirectSum.of (fun p => 𝒱 p) q ⟨v, h₂⟩ := by
    rintro p _ rfl v h₁ h₂
    rfl
  let dec (x : V) : DirectSum (ZMod 2) fun p => 𝒱 p :=
    ∑ l, DirectSum.of (fun p => 𝒱 p) (par l)
      ⟨φ.repr x l • φ l, (𝒱 (par l)).smul_mem _ (hφ l)⟩
  have hdec_add (x y : V) : dec (x + y) = dec x + dec y := by
    show ∑ l, _ = ∑ l, _ + ∑ l, _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    show φ.repr (x + y) l • φ l = φ.repr x l • φ l + φ.repr y l • φ l
    rw [map_add, Finsupp.add_apply, add_smul]
  have hdec_zero : dec 0 = 0 := by
    have h := hdec_add 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hdec_mem (p : ZMod 2) (x : V) (hx : x ∈ 𝒱 p) :
      dec x = DirectSum.of (fun p => 𝒱 p) p ⟨x, hx⟩ := by
    have hl (l : L) : φ.repr x l • φ l ∈ 𝒱 p := by
      by_cases h0 : φ.repr x l = 0
      · rw [h0, zero_smul]
        exact (𝒱 p).zero_mem
      · exact hx l h0 ▸ (𝒱 (par l)).smul_mem _ (hφ l)
    have hterm (l : L) : DirectSum.of (fun p => 𝒱 p) (par l)
        ⟨φ.repr x l • φ l, (𝒱 (par l)).smul_mem _ (hφ l)⟩ =
          DirectSum.of (fun p => 𝒱 p) p ⟨φ.repr x l • φ l, hl l⟩ := by
      by_cases h0 : φ.repr x l = 0
      · have h₁ : (⟨φ.repr x l • φ l, (𝒱 (par l)).smul_mem _ (hφ l)⟩ : 𝒱 (par l)) = 0 :=
          Subtype.ext (by show φ.repr x l • φ l = 0; rw [h0, zero_smul])
        have h₂ : (⟨φ.repr x l • φ l, hl l⟩ : 𝒱 p) = 0 :=
          Subtype.ext (by show φ.repr x l • φ l = 0; rw [h0, zero_smul])
        rw [h₁, h₂, map_zero, map_zero]
      · exact hcast (hx l h0) _ _ _
    show ∑ l, _ = _
    rw [Finset.sum_congr rfl fun l _ => hterm l, ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact φ.sum_repr x
  refine ⟨𝒱, ⟨dec, fun x => ?_, fun d => ?_⟩, hφ, fun p x hx => hx⟩
  · show DirectSum.coeAddMonoidHom 𝒱 (∑ l, _) = x
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact φ.sum_repr x
  · induction d using DirectSum.induction_on with
    | zero => rw [map_zero, hdec_zero]
    | of p x =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact hdec_mem p x.1 x.2
    | add a b ha hb => rw [map_add, hdec_add, ha, hb]

section Koszul

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
  {V L : Type*} [AddCommGroup V] [Module ℂ V] [Fintype L]
  (φ : Module.Basis L ℂ V) (par : L → ZMod 2)

/-- The coordinate of a tensor along a basis vector. -/
private noncomputable def tensorCoord (i : L) : A ⊗[ℂ] V →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap ∘ₗ LinearMap.lTensor A (φ.coord i)

private theorem tensorCoord_tmul (i : L) (x : A) (α : V) :
    tensorCoord φ i (x ⊗ₜ[ℂ] α) = φ.repr α i • x := by
  unfold tensorCoord
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  rfl

/-- The sign involution attached to a parity: the identity for the even parity, the parity
involution for the odd one. -/
private noncomputable def parityTwist (p : ZMod 2) : A →ₗ[ℂ] A :=
  if p = 0 then LinearMap.id else GradedAlgebra.proj 𝒜 0 - GradedAlgebra.proj 𝒜 1

private theorem parityTwist_apply (p j : ZMod 2) (y : A) (hy : y ∈ 𝒜 j) :
    parityTwist 𝒜 p y = (-1 : A) ^ (p.val * j.val) * y := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  unfold parityTwist
  rcases h2 p with rfl | rfl
  · rw [ite_eq_left rfl, ZMod.val_zero, zero_mul, pow_zero, one_mul, LinearMap.id_apply]
  · rw [ite_eq_right h01.symm, LinearMap.sub_apply, GradedAlgebra.proj_apply,
      GradedAlgebra.proj_apply]
    have hv : (1 : ZMod 2).val = 1 := rfl
    rcases h2 j with rfl | rfl
    · rw [DirectSum.decompose_of_mem_same 𝒜 hy, DirectSum.decompose_of_mem_ne 𝒜 hy h01,
        ZMod.val_zero, mul_zero, pow_zero, one_mul, sub_zero]
    · rw [DirectSum.decompose_of_mem_same 𝒜 hy, DirectSum.decompose_of_mem_ne 𝒜 hy h01.symm,
        hv, one_mul, pow_one, zero_sub, neg_one_mul]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M]

/-- The biadditive map with Koszul signs that takes given values on pairs of basis vectors. -/
private noncomputable def koszulMap (S : L → L → M) :
    (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ M :=
  AddMonoidHom.mk' (fun X => AddMonoidHom.mk' (fun Y =>
      ∑ i, ∑ j, (tensorCoord φ i X * parityTwist 𝒜 (par i) (tensorCoord φ j Y)) • S i j)
    fun Y Y' => by simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib])
  fun X X' => by
    ext Y
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_mul, add_smul,
      Finset.sum_add_distrib]

private theorem koszulMap_tmul_sign (S : L → L → M) (x y s : A) (α β : V)
    (hs : s = 1 ∨ s = -1)
    (h : ∀ a, φ.repr α a ≠ 0 → parityTwist 𝒜 (par a) y = s * y) :
    koszulMap 𝒜 φ par S (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
      (s * (x * y)) • ∑ a, ∑ b, (φ.repr α a * φ.repr β b) • S a b := by
  show ∑ a, ∑ b, _ = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensorCoord_tmul, tensorCoord_tmul]
  by_cases h0 : φ.repr α a = 0
  · rw [h0, zero_smul, zero_mul, zero_smul, zero_mul, zero_smul, smul_zero]
  rw [map_smul, h a h0, ← algebraMap_smul A (φ.repr α a * φ.repr β b) (S a b), smul_smul,
    smul_mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def]
  congr 2
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, mul_neg]

private theorem koszulMap_tmul (𝒱 : ZMod 2 → Submodule ℂ V)
    (h𝒱 : ∀ p x, x ∈ 𝒱 p → ∀ l, φ.repr x l ≠ 0 → par l = p) (S : L → L → M)
    (j k : ZMod 2) (x y : A) (α β : V) (hy : y ∈ 𝒜 j) (hα : α ∈ 𝒱 k) :
    koszulMap 𝒜 φ par S (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
      ((-1 : A) ^ (k.val * j.val) * (x * y)) •
        ∑ a, ∑ b, (φ.repr α a * φ.repr β b) • S a b :=
  koszulMap_tmul_sign 𝒜 φ par S x y _ α β (neg_one_pow_eq_or A _) fun a ha => by
    rw [h𝒱 k α hα a ha, parityTwist_apply 𝒜 k j y hy]

private theorem koszulMap_tmul_one (S : L → L → M) (x : A) (α β : V) :
    koszulMap 𝒜 φ par S (x ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β) =
      x • ∑ a, ∑ b, (φ.repr α a * φ.repr β b) • S a b := by
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  rw [koszulMap_tmul_sign 𝒜 φ par S x 1 1 α β (Or.inl rfl) fun a _ => by
    rw [parityTwist_apply 𝒜 (par a) 0 1 h1, ZMod.val_zero, mul_zero, pow_zero], one_mul, mul_one]

private theorem bilin_expand (B : BilinForm ℂ V) (α β : V) :
    ∑ a, ∑ b, (φ.repr α a * φ.repr β b) • algebraMap ℂ A (B (φ a) (φ b)) =
      algebraMap ℂ A (B α β) := by
  have hB : B α β = ∑ a, ∑ b, φ.repr α a * φ.repr β b * B (φ a) (φ b) := by
    conv_lhs => rw [← φ.sum_repr α, ← φ.sum_repr β]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hB, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul (algebraMap ℂ A) (φ.repr α a * φ.repr β b), Algebra.smul_def]

/-- The Koszul-signed extension of a bilinear form to `A ⊗ V`. -/
theorem koszulPairing_exists (𝒱 : ZMod 2 → Submodule ℂ V)
    (h𝒱 : ∀ p x, x ∈ 𝒱 p → ∀ l, φ.repr x l ≠ 0 → par l = p) (B : BilinForm ℂ V) :
    ∃ BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A,
      (∀ (i j k l : ZMod 2) (x y : A) (α β : V),
        x ∈ 𝒜 i → y ∈ 𝒜 j → α ∈ 𝒱 k → β ∈ 𝒱 l →
        BA (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
          (-1 : A) ^ (k.val * j.val) * (x * y * algebraMap ℂ A (B α β))) ∧
      ∀ (x : A) (α β : V), BA (x ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β) = x * algebraMap ℂ A (B α β) := by
  refine ⟨koszulMap 𝒜 φ par fun a b => algebraMap ℂ A (B (φ a) (φ b)),
    fun i j k l x y α β _ hy hα _ => ?_, fun x α β => ?_⟩
  · rw [koszulMap_tmul 𝒜 φ par 𝒱 h𝒱 _ j k x y α β hy hα, bilin_expand φ B α β, smul_eq_mul,
      mul_assoc]
  · rw [koszulMap_tmul_one 𝒜 φ par _ x α β, bilin_expand φ B α β, smul_eq_mul]

/-- The Koszul-signed biadditive product on `A ⊗ V` with given values on pairs of basis
vectors. -/
theorem koszulProduct_exists (𝒱 : ZMod 2 → Submodule ℂ V)
    (h𝒱 : ∀ p x, x ∈ 𝒱 p → ∀ l, φ.repr x l ≠ 0 → par l = p) (S : L → L → A ⊗[ℂ] V) :
    ∃ star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V),
      (∀ (i j k l : ZMod 2) (x y : A) (α β : V),
        x ∈ 𝒜 i → y ∈ 𝒜 j → α ∈ 𝒱 k → β ∈ 𝒱 l →
        star (x ⊗ₜ[ℂ] α) (y ⊗ₜ[ℂ] β) =
          ((-1 : A) ^ (k.val * j.val) * (x * y)) • star (1 ⊗ₜ[ℂ] α) (1 ⊗ₜ[ℂ] β)) ∧
      ∀ i j, star (1 ⊗ₜ[ℂ] φ i) (1 ⊗ₜ[ℂ] φ j) = S i j := by
  classical
  refine ⟨koszulMap 𝒜 φ par S, fun i j k l x y α β _ hy hα _ => ?_, fun i j => ?_⟩
  · rw [koszulMap_tmul 𝒜 φ par 𝒱 h𝒱 S j k x y α β hy hα, koszulMap_tmul_one 𝒜 φ par S 1 α β,
      one_smul]
  · rw [koszulMap_tmul_one 𝒜 φ par S 1, one_smul, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [φ.repr_self, φ.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_same, one_mul,
        one_smul]
    · intro b _ hb
      rw [φ.repr_self j, Finsupp.single_eq_of_ne hb, mul_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ j) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [φ.repr_self i, Finsupp.single_eq_of_ne ha, zero_mul, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h

end Koszul

end HodgeAtoms
