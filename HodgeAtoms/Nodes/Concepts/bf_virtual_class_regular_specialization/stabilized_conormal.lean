module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Exact
import StacksFrontier.Deformation.Artin.Infinitesimal.TwoFibreTangentExact

public section

set_option autoImplicit false

namespace HodgeAtoms

variable {R A B I D : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup I] [Module R I] [AddCommGroup D] [Module R D]

/-- Stabilizing the comparison of two affine presentations by the ambient
differentials gives a surjection, even for a non-injective map on kernels. -/
theorem exists_stabilizedConormalComparison [Module.Projective R D]
    (δ : A →ₗ[R] B) (d : I →ₗ[R] D) (u : A →ₗ[R] I) (v : B →ₗ[R] D)
    (comm : ∀ a, v (δ a) = d (u a))
    (ker : ∀ i, d i = 0 → ∃ a, δ a = 0 ∧ u a = i)
    (inj : ∀ b, v b ∈ LinearMap.range d → b ∈ LinearMap.range δ)
    (surj : ∀ y, ∃ b, v b - y ∈ LinearMap.range d) :
    ∃ σ : D →ₗ[R] B × I, (v.coprod (-d)).comp σ = LinearMap.id ∧
      Function.Surjective ((δ.prod u).coprod σ) := by
  have hex : Function.Exact (δ.prod u) (v.coprod (-d)) := by
    apply Stacks.Deformation.Artin.exact_prod_coprod_neg
    intro b i
    constructor
    · intro h
      obtain ⟨a, ha⟩ := inj b ⟨i, h.symm⟩
      obtain ⟨z, hz, hu⟩ := ker (i - u a) (by rw [map_sub, ← comm, ha, h, sub_self])
      exact ⟨z + a, by rw [map_add, hz, zero_add, ha], by rw [map_add, hu, sub_add_cancel]⟩
    · rintro ⟨a, rfl, rfl⟩
      exact comm a
  have hepi : Function.Surjective (v.coprod (-d)) := by
    intro y
    obtain ⟨b, i, hi⟩ := surj y
    exact ⟨(b, i), by simp [hi]⟩
  obtain ⟨σ, hs⟩ := Module.projective_lifting_property _ LinearMap.id hepi
  exact ⟨σ, hs, hex.surjective_coprod (π₁ := LinearMap.id) (π₂ := LinearMap.id)
    Function.surjective_id Function.surjective_id hs⟩

/-- A translation-invariant family of linear forms has a unique representative
with a prescribed extra coordinate whenever it has a representative. -/
theorem stabilizedConormalPoint_iff {M : Type*} [AddCommGroup M] [Module R M]
    (f : A →ₗ[R] B) (g : B →ₗ[R] D) (σ : D →ₗ[R] B)
    (hz : ∀ a, g (f a) = 0) (hs : g.comp σ = LinearMap.id)
    (hep : Function.Surjective (f.coprod σ))
    (C : Set (B →ₗ[R] M))
    (stable : ∀ l ∈ C, ∀ t : D →ₗ[R] M, l + t.comp g ∈ C)
    (m : A →ₗ[R] M) (q : D →ₗ[R] M) :
    (∃ l ∈ C, l.comp f = m) ↔
      ∃! l : B →ₗ[R] M, l ∈ C ∧ l.comp f = m ∧ l.comp σ = q := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    let t := q - l.comp σ
    have hf : (l + t.comp g).comp f = l.comp f := by ext a; simp [hz]
    have hq : (l + t.comp g).comp σ = q := by
      ext x
      have h := LinearMap.congr_fun hs x
      change g (σ x) = x at h
      simp [h, t]
    refine ⟨_, ⟨stable l hl t, hf, hq⟩, ?_⟩
    rintro l' ⟨_, h₁, h₂⟩
    ext b
    obtain ⟨⟨a, x⟩, rfl⟩ := hep b
    change l' (f a + σ x) = (l + t.comp g) (f a + σ x)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun (h₁.trans hf.symm) a)
      (LinearMap.congr_fun (h₂.trans hq.symm) x)
  · rintro ⟨l, ⟨hl, hf, _⟩, _⟩
    exact ⟨l, hl, hf⟩

end HodgeAtoms
