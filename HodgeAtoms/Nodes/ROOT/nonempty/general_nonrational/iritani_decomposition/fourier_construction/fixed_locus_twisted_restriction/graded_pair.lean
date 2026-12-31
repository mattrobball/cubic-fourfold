module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.BilinearMap

public section
open scoped TensorProduct
open Ideal.AssociatedGraded
namespace HodgeAtoms

variable {k A B T : Type} [Field k] [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- Extend the graded pairings to linear maps on the ambient tensor product. -/
theorem bigJFixed_graded_pair (I : Ideal A) (J : Ideal B)
    (f : I.AssociatedGraded →+* T) (g : J.AssociatedGraded →+* T)
    (hf : ∀ a : k, f (algebraMap A _ (algebraMap k A a)) = algebraMap k T a)
    (hg : ∀ b : k, g (algebraMap B _ (algebraMap k B b)) = algebraMap k T b) :
    ∃ F : ℕ → (A ⊗[k] B) →+ T, ∀ i j (x : ↥(I^i)) (y : ↥(J^j)),
      F (i+j) (x.val ⊗ₜ[k] y.val) = f (mk I i x) * g (mk J j y) ∧
      ∀ n < i+j, F n (x.val ⊗ₜ[k] y.val) = 0 := by
  have hexF : ∀ i : ℕ, ∃ F : A →ₗ[k] T, ∀ x : ↥(I^i), F x.val = f (mk I i x) := by
    intro i
    have memI : ∀ z : ↥((I^i).restrictScalars k), z.val ∈ I^i :=
      fun z => (Submodule.restrictScalars_mem k (I^i) z.val).mp z.property
    let φ : ↥((I^i).restrictScalars k) →ₗ[k] T :=
      { toFun := fun x => f (mk I i ⟨x.val, memI x⟩)
        map_add' := by
          intro x y
          show f (mk I i ⟨(x + y).val, memI (x + y)⟩) =
            f (mk I i ⟨x.val, memI x⟩) +
              f (mk I i ⟨y.val, memI y⟩)
          rw [← map_add f, ← map_add (mk I i)]
          congr 2
        map_smul' := by
          intro c x
          show f (mk I i ⟨(c • x).val, memI (c • x)⟩) =
            c • f (mk I i ⟨x.val, memI x⟩)
          have h1 : (⟨(c • x).val, memI (c • x)⟩ : ↥(I^i)) =
              (algebraMap k A c) • ⟨x.val, memI x⟩ := by
            ext1
            simp [Algebra.smul_def]
          calc f (mk I i ⟨(c • x).val, memI (c • x)⟩)
              = f (mk I i ((algebraMap k A c) •
                  ⟨x.val, memI x⟩)) := by rw [h1]
            _ = f ((algebraMap k A c) • mk I i ⟨x.val, memI x⟩) := by
                  rw [map_smul]
            _ = algebraMap k T c * f (mk I i ⟨x.val, memI x⟩) := by
                  rw [Algebra.smul_def, map_mul, hf c]
            _ = c • f (mk I i ⟨x.val, memI x⟩) :=
                  (Algebra.smul_def c _).symm }
    obtain ⟨G, hG⟩ := LinearMap.exists_extend φ
    refine ⟨G, fun x => ?_⟩
    have hx := LinearMap.congr_fun hG
      ⟨x.val, (Submodule.restrictScalars_mem k (I^i) x.val).mpr x.property⟩
    simpa [φ] using hx
  have hexG : ∀ j : ℕ, ∃ G : B →ₗ[k] T, ∀ y : ↥(J^j), G y.val = g (mk J j y) := by
    intro j
    have memJ : ∀ z : ↥((J^j).restrictScalars k), z.val ∈ J^j :=
      fun z => (Submodule.restrictScalars_mem k (J^j) z.val).mp z.property
    let φ : ↥((J^j).restrictScalars k) →ₗ[k] T :=
      { toFun := fun y => g (mk J j ⟨y.val, memJ y⟩)
        map_add' := by
          intro x y
          show g (mk J j ⟨(x + y).val, memJ (x + y)⟩) =
            g (mk J j ⟨x.val, memJ x⟩) +
              g (mk J j ⟨y.val, memJ y⟩)
          rw [← map_add g, ← map_add (mk J j)]
          congr 2
        map_smul' := by
          intro c x
          show g (mk J j ⟨(c • x).val, memJ (c • x)⟩) =
            c • g (mk J j ⟨x.val, memJ x⟩)
          have h1 : (⟨(c • x).val, memJ (c • x)⟩ : ↥(J^j)) =
              (algebraMap k B c) • ⟨x.val, memJ x⟩ := by
            ext1
            simp [Algebra.smul_def]
          calc g (mk J j ⟨(c • x).val, memJ (c • x)⟩)
              = g (mk J j ((algebraMap k B c) •
                  ⟨x.val, memJ x⟩)) := by rw [h1]
            _ = g ((algebraMap k B c) • mk J j ⟨x.val, memJ x⟩) := by
                  rw [map_smul]
            _ = algebraMap k T c * g (mk J j ⟨x.val, memJ x⟩) := by
                  rw [Algebra.smul_def, map_mul, hg c]
            _ = c • g (mk J j ⟨x.val, memJ x⟩) :=
                  (Algebra.smul_def c _).symm }
    obtain ⟨G, hG⟩ := LinearMap.exists_extend φ
    refine ⟨G, fun y => ?_⟩
    have hy := LinearMap.congr_fun hG
      ⟨y.val, (Submodule.restrictScalars_mem k (J^j) y.val).mpr y.property⟩
    simpa [φ] using hy
  choose Fext hFext using hexF
  choose Gext hGext using hexG
  have hFzero : ∀ p (a : A), a ∈ I ^ (p + 1) → Fext p a = 0 := by
    intro p a ha
    have ha' : a ∈ I ^ p := Ideal.pow_le_pow_right (show p ≤ p + 1 by omega) ha
    have h1 := hFext p ⟨a, ha'⟩
    have h2 : mk I p ⟨a, ha'⟩ = 0 := (mk_eq_zero_iff ⟨a, ha'⟩).mpr ha
    rw [h2, map_zero] at h1
    exact h1
  have hGzero : ∀ p (b : B), b ∈ J ^ (p + 1) → Gext p b = 0 := by
    intro p b hb
    have hb' : b ∈ J ^ p := Ideal.pow_le_pow_right (show p ≤ p + 1 by omega) hb
    have h1 := hGext p ⟨b, hb'⟩
    have h2 : mk J p ⟨b, hb'⟩ = 0 := (mk_eq_zero_iff ⟨b, hb'⟩).mpr hb
    rw [h2, map_zero] at h1
    exact h1
  have heval : ∀ n (a : A) (b : B),
      (∑ i ∈ Finset.range (n + 1),
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext i) (Gext (n - i))))
          (a ⊗ₜ[k] b) =
        ∑ i ∈ Finset.range (n + 1), Fext i a * Gext (n - i) b := by
    intro n a b
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
    rfl
  refine ⟨fun n =>
    (∑ i ∈ Finset.range (n + 1),
      TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext i) (Gext (n - i)))).toAddMonoidHom,
    fun i j x y => ⟨?_, ?_⟩⟩
  · show ((∑ p ∈ Finset.range (i + j + 1),
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext p) (Gext (i + j - p)))).toAddMonoidHom)
        (x.val ⊗ₜ[k] y.val) = _
    rw [LinearMap.toAddMonoidHom_coe]
    show (∑ p ∈ Finset.range (i + j + 1),
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext p) (Gext (i + j - p))))
        (x.val ⊗ₜ[k] y.val) = _
    rw [heval]
    have hterm : ∀ p ∈ Finset.range (i + j + 1), p ≠ i →
        Fext p x.val * Gext (i + j - p) y.val = 0 := by
      intro p hpmem hp
      rw [Finset.mem_range] at hpmem
      by_cases hlt : p < i
      · have hm : x.val ∈ I ^ (p + 1) :=
          Ideal.pow_le_pow_right (show p + 1 ≤ i by omega) x.property
        rw [hFzero p x.val hm, zero_mul]
      · have hm : y.val ∈ J ^ (i + j - p + 1) :=
          Ideal.pow_le_pow_right (show i + j - p + 1 ≤ j by omega) y.property
        rw [hGzero (i + j - p) y.val hm, mul_zero]
    rw [Finset.sum_eq_single i hterm (by
      intro hi
      exact (hi (Finset.mem_range.mpr (by omega))).elim)]
    rw [show i + j - i = j by omega, hFext i x, hGext j y]
  · intro n hn
    show ((∑ p ∈ Finset.range (n + 1),
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext p) (Gext (n - p)))).toAddMonoidHom)
        (x.val ⊗ₜ[k] y.val) = 0
    rw [LinearMap.toAddMonoidHom_coe]
    show (∑ p ∈ Finset.range (n + 1),
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ (Fext p) (Gext (n - p))))
        (x.val ⊗ₜ[k] y.val) = 0
    rw [heval]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_range] at hp
    by_cases hlt : p < i
    · have hm : x.val ∈ I ^ (p + 1) :=
        Ideal.pow_le_pow_right (show p + 1 ≤ i by omega) x.property
      rw [hFzero p x.val hm, zero_mul]
    · have hm : y.val ∈ J ^ (n - p + 1) :=
        Ideal.pow_le_pow_right (show n - p + 1 ≤ j by omega) y.property
      rw [hGzero (n - p) y.val hm, mul_zero]

end HodgeAtoms
