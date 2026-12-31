module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Descent of linear relations from a flat local chart

Here `A → A'` is flat, `A'` is local, `Q` is the preimage of its maximal ideal, `I ⊆ Q` is a
finitely generated ideal of `A`, and `φ₀ : IA' → A'` generates, together with the inclusion, all
linear maps `IA' → A'`. A linear map `ψ : I → A` is *nondegenerate* if the coefficient of `φ₀`
in any such representation of it is a unit.
-/

public section

namespace HodgeAtoms

open IsLocalRing TensorProduct

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']

/-- An element which vanishes after flat base change to a local ring is killed by an element
outside the preimage of the maximal ideal. -/
@[blueprint "HodgeAtoms.exists_smul_eq_zero_of_one_tmul"]
theorem exists_smul_eq_zero_of_one_tmul [IsLocalRing A'] [Module.Flat A A']
    (Q : Ideal A) (hQ : (maximalIdeal A').comap (algebraMap A A') = Q)
    {M : Type*} [AddCommGroup M] [Module A M] (x : M) (hx : (1 : A') ⊗ₜ[A] x = 0) :
    ∃ s : A, s ∉ Q ∧ s • x = 0 := by
  let J : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M x)
  have hJ : ¬ J ≤ Q := by
    intro hle
    let g : (A ⧸ J) →ₗ[A] M := J.liftQ (LinearMap.toSpanSingleton A M x) le_rfl
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
    have hg' := Module.Flat.lTensor_preserves_injective_linearMap (M := A') g hg
    have h0 : (1 : A') ⊗ₜ[A] (Ideal.Quotient.mk J 1) = 0 := by
      apply hg'
      rw [LinearMap.lTensor_tmul, map_zero]
      have : g (Ideal.Quotient.mk J 1) = x := by
        change (1 : A) • x = x
        exact one_smul A x
      rw [this, hx]
    have h1 := congrArg (TensorProduct.tensorQuotEquivQuotSMul A' J) h0
    rw [map_zero] at h1
    have h2 : (1 : A') ∈ J • (⊤ : Submodule A A') := by
      have h3 : (Submodule.Quotient.mk ((1 : A) • (1 : A')) :
          A' ⧸ J • (⊤ : Submodule A A')) = 0 := by
        rw [← TensorProduct.tensorQuotEquivQuotSMul_tmul_mk]
        exact h1
      rw [one_smul] at h3
      exact (Submodule.Quotient.mk_eq_zero _).mp h3
    rw [Ideal.smul_top_eq_map] at h2
    have h4 : (1 : A') ∈ maximalIdeal A' :=
      (Ideal.map_le_iff_le_comap.mpr (hQ.symm ▸ hle)) h2
    exact (maximalIdeal.isMaximal A').ne_top ((Ideal.eq_top_iff_one _).mpr h4)
  obtain ⟨s, hs, hsQ⟩ := Set.not_subset.mp hJ
  exact ⟨s, hsQ, hs⟩

/-- Two linear maps on the extension of an ideal agree if they agree on the images of the
elements of the ideal. -/
@[blueprint "HodgeAtoms.linearMap_ext_map_ideal"]
theorem linearMap_ext_map_ideal (I : Ideal A) {N : Type*} [AddCommGroup N] [Module A' N]
    (φ ψ : I.map (algebraMap A A') →ₗ[A'] N)
    (h : ∀ f : I, φ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ =
      ψ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩) : φ = ψ := by
  refine LinearMap.ext fun ⟨g, hg⟩ => ?_
  change g ∈ Ideal.span (algebraMap A A' '' (I : Set A)) at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, hf, rfl⟩ := hg
    exact h ⟨f, hf⟩
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | add x y hx hy ihx ihy =>
    exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ (· + ·) ihx ihy).trans (map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | smul a x hx ih =>
    exact (map_smul φ a ⟨x, hx⟩).trans
      ((congrArg (a • ·) ih).trans (map_smul ψ a ⟨x, hx⟩).symm)

/-- A linear map from an ideal to the ring extends along a flat ring map. -/
@[blueprint "HodgeAtoms.exists_linearMap_map_ideal"]
theorem exists_linearMap_map_ideal [Module.Flat A A'] (I : Ideal A) (ψ : I →ₗ[A] A) :
    ∃ ψ' : I.map (algebraMap A A') →ₗ[A'] A', ∀ f : I,
      ψ' ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ = algebraMap A A' (ψ f) := by
  let μ : A' ⊗[A] I →ₗ[A'] A' :=
    (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap ∘ₗ I.subtype.baseChange A'
  let ν : A' ⊗[A] I →ₗ[A'] A' :=
    (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap ∘ₗ ψ.baseChange A'
  have hμt : ∀ (a : A') (f : I), μ (a ⊗ₜ f) = algebraMap A A' f * a := fun a f => by
    change TensorProduct.AlgebraTensorModule.rid A A' A' (a ⊗ₜ (f : A)) = _
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  have hνt : ∀ (a : A') (f : I), ν (a ⊗ₜ f) = algebraMap A A' (ψ f) * a := fun a f => by
    change TensorProduct.AlgebraTensorModule.rid A A' A' (a ⊗ₜ ψ f) = _
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  have hμ : Function.Injective μ := by
    refine (TensorProduct.AlgebraTensorModule.rid A A' A').injective.comp ?_
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A') I.subtype
      Subtype.val_injective
  have hrange : LinearMap.range μ = I.map (algebraMap A A') := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a f =>
        rw [hμt]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ f.2)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨1 ⊗ₜ ⟨f, hf⟩, (hμt 1 ⟨f, hf⟩).trans (mul_one _)⟩
  let e : A' ⊗[A] I ≃ₗ[A'] I.map (algebraMap A A') :=
    (LinearEquiv.ofInjective μ hμ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨ν ∘ₗ e.symm.toLinearMap, fun f => ?_⟩
  have h1 : e.symm ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ = 1 ⊗ₜ f := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    exact ((hμt 1 f).trans (mul_one _)).symm
  change ν (e.symm _) = _
  rw [h1, hνt, mul_one]

variable [IsLocalRing A'] [Module.Flat A A']

/-- Two nondegenerate linear maps `I → A` differ, after inverting an element outside `Q`, by a
unit factor and a multiple of the inclusion. -/
@[blueprint "HodgeAtoms.exists_relation_of_nondegenerate"]
theorem exists_relation_of_nondegenerate (Q : Ideal A) [Q.IsPrime]
    (hQ : (maximalIdeal A').comap (algebraMap A A') = Q)
    (I : Ideal A) (hI : I.FG) (hIQ : I ≤ Q)
    (φ₀ : I.map (algebraMap A A') →ₗ[A'] A')
    (hgen : ∀ φ : I.map (algebraMap A A') →ₗ[A'] A',
      ∃ l m : A', ∀ g, φ g = l * φ₀ g + m * (g : A'))
    (hex : ∀ l m : A', (∀ g : I.map (algebraMap A A'), l * φ₀ g + m * (g : A') = 0) →
      ∃ hl : l ∈ I.map (algebraMap A A'), φ₀ ⟨l, hl⟩ = -m)
    (ψ₁ ψ₂ : I →ₗ[A] A)
    (h₁ : ∀ l m : A', (∀ f : I, algebraMap A A' (ψ₁ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f) → IsUnit l)
    (h₂ : ∀ l m : A', (∀ f : I, algebraMap A A' (ψ₂ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f) → IsUnit l) :
    ∃ s w c : A, s ∉ Q ∧ w ∉ Q ∧ ∀ f : I, s * ψ₂ f = w * ψ₁ f + c * f := by
  have hrep : ∀ ψ : I →ₗ[A] A, ∃ l m : A', ∀ f : I, algebraMap A A' (ψ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f := by
    intro ψ
    obtain ⟨ψ', hψ'⟩ := exists_linearMap_map_ideal (A' := A') I ψ
    obtain ⟨l, m, h⟩ := hgen ψ'
    exact ⟨l, m, fun f => (hψ' f).symm.trans (h _)⟩
  obtain ⟨l₁, m₁, e₁⟩ := hrep ψ₁
  obtain ⟨l₂, m₂, e₂⟩ := hrep ψ₂
  have u₁ := h₁ l₁ m₁ e₁
  have u₂ := h₂ l₂ m₂ e₂
  obtain ⟨v, hv⟩ := u₁.exists_left_inv
  have hvu : IsUnit v := IsUnit.of_mul_eq_one l₁ hv
  set w' : A' := l₂ * v with hw'
  set c' : A' := m₂ - w' * m₁ with hc'
  have hsol : ∀ f : I, algebraMap A A' (ψ₂ f) =
      w' * algebraMap A A' (ψ₁ f) + c' * algebraMap A A' f := by
    intro f
    rw [e₁ f, e₂ f, hc', hw']
    linear_combination
      (-(l₂ * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩)) * hv
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hgI : ∀ i, g i ∈ I := fun i => hg ▸ Submodule.subset_span ⟨i, rfl⟩
  let T : A × A →ₗ[A] (Fin n → A) :=
    (LinearMap.toSpanSingleton A _ fun i => ψ₁ ⟨g i, hgI i⟩).coprod
      (LinearMap.toSpanSingleton A _ g)
  let y : Fin n → A := fun i => ψ₂ ⟨g i, hgI i⟩
  have hy : (1 : A') ⊗ₜ[A] (Submodule.Quotient.mk y : (Fin n → A) ⧸ LinearMap.range T) = 0 := by
    have h1 : (1 : A') ⊗ₜ[A] y =
        T.lTensor A' (w' ⊗ₜ ((1 : A), (0 : A)) + c' ⊗ₜ ((0 : A), (1 : A))) := by
      apply (TensorProduct.piScalarRight A A' A' (Fin n)).injective
      rw [map_add (T.lTensor A'), LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        map_add (TensorProduct.piScalarRight A A' A' (Fin n))]
      funext i
      have hT1 : T ((1 : A), (0 : A)) = fun i => ψ₁ ⟨g i, hgI i⟩ := by
        simp [T]
      have hT2 : T ((0 : A), (1 : A)) = g := by
        simp [T]
      rw [hT1, hT2]
      simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        Pi.add_apply, Algebra.smul_def, mul_one, y]
      rw [hsol, mul_comm w', mul_comm c']
    have h2 := congrArg ((LinearMap.range T).mkQ.lTensor A') h1
    rw [LinearMap.lTensor_tmul, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply] at h2
    exact h2
  obtain ⟨s, hs, hsy⟩ := exists_smul_eq_zero_of_one_tmul Q hQ _ hy
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsy
  obtain ⟨⟨w, c⟩, hwc⟩ := hsy
  have hgen' : ∀ f : I, s * ψ₂ f = w * ψ₁ f + c * f := by
    have h1 : ∀ i, s * ψ₂ ⟨g i, hgI i⟩ = w * ψ₁ ⟨g i, hgI i⟩ + c * g i := fun i =>
      (congrFun hwc i).symm
    have h2 : s • ψ₂ = w • ψ₁ + c • I.subtype := by
      apply LinearMap.ext_on_range (v := fun i => (⟨g i, hgI i⟩ : I))
      · apply Submodule.map_injective_of_injective (f := I.subtype) Subtype.val_injective
        rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
        exact hg
      · exact h1
    exact fun f => LinearMap.congr_fun h2 f
  refine ⟨s, w, c, hs, fun hw => ?_, hgen'⟩
  have hdiff : ∀ h : I.map (algebraMap A A'),
      ((algebraMap A A' w - algebraMap A A' s * w') * l₁) * φ₀ h +
        ((algebraMap A A' w - algebraMap A A' s * w') * m₁ +
          (algebraMap A A' c - algebraMap A A' s * c')) * (h : A') = 0 := by
    have key := linearMap_ext_map_ideal I
      (((algebraMap A A' w - algebraMap A A' s * w') * l₁) • φ₀ +
        ((algebraMap A A' w - algebraMap A A' s * w') * m₁ +
          (algebraMap A A' c - algebraMap A A' s * c')) •
          (I.map (algebraMap A A')).subtype) 0 fun f => by
      have h1 := congrArg (algebraMap A A') (hgen' f)
      rw [map_add, map_mul, map_mul, map_mul] at h1
      change ((algebraMap A A' w - algebraMap A A' s * w') * l₁) *
          φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ +
        ((algebraMap A A' w - algebraMap A A' s * w') * m₁ +
          (algebraMap A A' c - algebraMap A A' s * c')) * algebraMap A A' f = 0
      linear_combination (-1 : A') * h1 + (algebraMap A A' s) * hsol f -
        (algebraMap A A' w - algebraMap A A' s * w') * e₁ f
    exact fun h => LinearMap.congr_fun key h
  obtain ⟨hl, -⟩ := hex _ _ hdiff
  have hle : I.map (algebraMap A A') ≤ maximalIdeal A' :=
    Ideal.map_le_iff_le_comap.mpr (hQ.symm ▸ hIQ)
  have h1 : algebraMap A A' w - algebraMap A A' s * w' ∈ maximalIdeal A' :=
    (Ideal.mul_unit_mem_iff_mem _ u₁).mp (hle hl)
  have h2 : algebraMap A A' w ∈ maximalIdeal A' := by
    change w ∈ (maximalIdeal A').comap (algebraMap A A')
    rw [hQ]
    exact hw
  have h3 : algebraMap A A' s * w' ∈ maximalIdeal A' := by
    have := sub_mem h2 h1
    rwa [sub_sub_cancel] at this
  have hsu : IsUnit (algebraMap A A' s) := by
    refine notMem_maximalIdeal.mp fun h => hs ?_
    rw [← hQ]
    exact h
  exact (maximalIdeal.isMaximal A').ne_top
    (Ideal.eq_top_of_isUnit_mem _ h3 (hsu.mul (u₂.mul hvu)))

/-- A nondegenerate linear map `ψ : I → A` satisfies only the trivial linear relations: if
`a ψ f + b f = 0` for all `f`, then near `Q` one has `a ∈ I` and `ψ a = -b`. -/
@[blueprint "HodgeAtoms.exists_mem_of_nondegenerate"]
theorem exists_mem_of_nondegenerate (Q : Ideal A) [Q.IsPrime]
    (hQ : (maximalIdeal A').comap (algebraMap A A') = Q) (I : Ideal A)
    (φ₀ : I.map (algebraMap A A') →ₗ[A'] A')
    (hgen : ∀ φ : I.map (algebraMap A A') →ₗ[A'] A',
      ∃ l m : A', ∀ g, φ g = l * φ₀ g + m * (g : A'))
    (hex : ∀ l m : A', (∀ g : I.map (algebraMap A A'), l * φ₀ g + m * (g : A') = 0) →
      ∃ hl : l ∈ I.map (algebraMap A A'), φ₀ ⟨l, hl⟩ = -m)
    (ψ : I →ₗ[A] A)
    (h : ∀ l m : A', (∀ f : I, algebraMap A A' (ψ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f) → IsUnit l)
    (a b : A) (hab : ∀ f : I, a * ψ f + b * f = 0) :
    ∃ s : A, s ∉ Q ∧ ∃ hsa : s * a ∈ I, ψ ⟨s * a, hsa⟩ = -(s * b) := by
  obtain ⟨ψ', hψ'⟩ := exists_linearMap_map_ideal (A' := A') I ψ
  obtain ⟨l, m, hlm⟩ := hgen ψ'
  have e : ∀ f : I, algebraMap A A' (ψ f) =
      l * φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ + m * algebraMap A A' f :=
    fun f => (hψ' f).symm.trans (hlm _)
  have u := h l m e
  have hdiff : ∀ g : I.map (algebraMap A A'),
      (algebraMap A A' a * l) * φ₀ g +
        (algebraMap A A' a * m + algebraMap A A' b) * (g : A') = 0 := by
    have key := linearMap_ext_map_ideal I
      ((algebraMap A A' a * l) • φ₀ + (algebraMap A A' a * m + algebraMap A A' b) •
        (I.map (algebraMap A A')).subtype) 0 fun f => by
      have h1 := congrArg (algebraMap A A') (hab f)
      rw [map_add, map_mul, map_mul, map_zero] at h1
      change (algebraMap A A' a * l) *
          φ₀ ⟨algebraMap A A' f, Ideal.mem_map_of_mem _ f.2⟩ +
        (algebraMap A A' a * m + algebraMap A A' b) * algebraMap A A' f = 0
      linear_combination h1 - (algebraMap A A' a) * e f
    exact fun g => LinearMap.congr_fun key g
  obtain ⟨hl, hφ⟩ := hex _ _ hdiff
  have ha : algebraMap A A' a ∈ I.map (algebraMap A A') :=
    (Ideal.mul_unit_mem_iff_mem _ u).mp hl
  have h1 : (1 : A') ⊗ₜ[A] (Ideal.Quotient.mk I a) = 0 := by
    apply (TensorProduct.tensorQuotEquivQuotSMul A' I).injective
    rw [map_zero]
    rw [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, Submodule.Quotient.mk_eq_zero,
      Ideal.smul_top_eq_map, Algebra.smul_def, mul_one]
    exact ha
  obtain ⟨s, hs, hsa⟩ := exists_smul_eq_zero_of_one_tmul Q hQ _ h1
  have hsaI : s * a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hsa
  have h2 : algebraMap A A' (ψ ⟨s * a, hsaI⟩ + s * b) = 0 := by
    have h3 : l * φ₀ ⟨algebraMap A A' (s * a), Ideal.mem_map_of_mem _ hsaI⟩ =
        algebraMap A A' s * -(algebraMap A A' a * m + algebraMap A A' b) := by
      have h4 : l • (⟨algebraMap A A' (s * a), Ideal.mem_map_of_mem _ hsaI⟩ :
            I.map (algebraMap A A')) = algebraMap A A' s • ⟨algebraMap A A' a * l, hl⟩ := by
        apply Subtype.ext
        change l * algebraMap A A' (s * a) = algebraMap A A' s * (algebraMap A A' a * l)
        rw [map_mul]
        ring
      have h5 := congrArg φ₀ h4
      rw [map_smul, map_smul, hφ] at h5
      exact h5
    rw [map_add, e ⟨s * a, hsaI⟩, h3, map_mul, map_mul]
    ring
  have h3 : (1 : A') ⊗ₜ[A] (ψ ⟨s * a, hsaI⟩ + s * b) = 0 := by
    apply (TensorProduct.AlgebraTensorModule.rid A A' A').injective
    rw [TensorProduct.AlgebraTensorModule.rid_tmul, map_zero, Algebra.smul_def, mul_one]
    exact h2
  obtain ⟨t, ht, ht0⟩ := exists_smul_eq_zero_of_one_tmul Q hQ _ h3
  have htsa : t * s * a ∈ I := by
    rw [mul_assoc]
    exact I.mul_mem_left t hsaI
  refine ⟨t * s, fun hmem => ?_, htsa, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
    exacts [ht h, hs h]
  have h4 : (⟨t * s * a, htsa⟩ : I) = t • ⟨s * a, hsaI⟩ :=
    Subtype.ext (mul_assoc t s a)
  rw [h4, map_smul, smul_eq_mul]
  rw [smul_eq_mul] at ht0
  linear_combination ht0

end HodgeAtoms
