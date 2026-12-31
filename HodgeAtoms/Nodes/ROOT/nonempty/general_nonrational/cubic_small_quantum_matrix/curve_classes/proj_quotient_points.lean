module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Let `f : A → B` be a surjective map of graded rings inducing a morphism `Proj B → Proj A`. A
point `p` of `Proj A` lies in the image of this morphism if and only if the homogeneous prime of
`p` contains the kernel of `f`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points"]
theorem mem_range_proj_map_iff {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hsurj : Function.Surjective f) (p : Proj 𝒜) :
    p ∈ Set.range (Proj.map f hf).base ↔
      ∀ a, f a = 0 → a ∈ (show ProjectiveSpectrum 𝒜 from p).asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ a ha
    change f a ∈ (show ProjectiveSpectrum ℬ from y).asHomogeneousIdeal.toIdeal
    rw [ha]
    exact Ideal.zero_mem _
  intro hp
  revert hp
  change ProjectiveSpectrum 𝒜 at p
  intro hp
  let g : A →+* B := f
  have hgsurj : Function.Surjective g := hsurj
  have hker : RingHom.ker g ≤ p.asHomogeneousIdeal.toIdeal := fun a ha => hp a ha
  have hprimeA : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  have hprime : (p.asHomogeneousIdeal.map f).toIdeal.IsPrime := by
    rw [HomogeneousIdeal.toIdeal_map]
    exact Ideal.map_isPrime_of_surjective hgsurj hker
  have hmem : ∀ a, f a ∈ (p.asHomogeneousIdeal.map f).toIdeal ↔
      a ∈ p.asHomogeneousIdeal.toIdeal := by
    intro a
    rw [HomogeneousIdeal.toIdeal_map]
    change g a ∈ Ideal.map g _ ↔ _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective g hgsurj, ← RingHom.ker_eq_comap_bot]
    simp [sup_eq_left.2 hker]
  refine ⟨(⟨p.asHomogeneousIdeal.map f, hprime, ?_⟩ : ProjectiveSpectrum ℬ), ?_⟩
  · intro hle
    apply p.not_irrelevant_le
    change (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asHomogeneousIdeal.toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi a ha
    exact (hmem a).1 (hle (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hi (f.map_mem ha)))
  · change ProjectiveSpectrum.comap f hf _ = p
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.toIdeal_injective
    ext a
    exact hmem a

end HodgeAtoms
