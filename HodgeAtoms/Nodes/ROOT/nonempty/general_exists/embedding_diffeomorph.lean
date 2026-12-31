module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A diffeomorphism of the ambient manifold that carries the image of one smooth embedding onto the
image of another restricts to a diffeomorphism of the sources. -/
@[blueprint "nl_embedding_diffeomorph"]
theorem exists_diffeomorph_of_image_range {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' E'' H H' H'' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
    {J : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace N] [ChartedSpace H'' N] {n : WithTop ℕ∞}
    [IsManifold I n M] [IsManifold I' n M'] [IsManifold J n N]
    {f : M → N} {g : M' → N} (hf : Manifold.IsSmoothEmbedding I J n f)
    (hg : Manifold.IsSmoothEmbedding I' J n g) (Ψ : N ≃ₘ^n⟮J, J⟯ N)
    (h : Ψ '' Set.range f = Set.range g) :
    ∃ ψ : M ≃ₘ^n⟮I, I'⟯ M', ∀ x, g (ψ x) = Ψ (f x) := by
  have h1 (x : M) : ∃ y, g y = Ψ (f x) := by
    have : Ψ (f x) ∈ Set.range g := h ▸ ⟨f x, ⟨x, rfl⟩, rfl⟩
    exact this
  have h2 (y : M') : ∃ x, f x = Ψ.symm (g y) := by
    have : g y ∈ Ψ '' Set.range f := h ▸ ⟨y, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := this
    exact ⟨x, by rw [← hx, Ψ.symm_apply_apply]⟩
  choose a ha using h1
  choose b hb using h2
  have hfi : Function.Injective f := hf.isEmbedding.injective
  have hgi : Function.Injective g := hg.isEmbedding.injective
  have hsa : ContMDiff I I' n a := by
    refine hg.contMDiff_iff_comp.mpr ?_
    rw [show g ∘ a = Ψ ∘ f from funext ha]
    exact Ψ.contMDiff.comp hf.contMDiff
  have hsb : ContMDiff I' I n b := by
    refine hf.contMDiff_iff_comp.mpr ?_
    rw [show f ∘ b = Ψ.symm ∘ g from funext hb]
    exact Ψ.symm.contMDiff.comp hg.contMDiff
  refine ⟨{ toFun := a, invFun := b, left_inv := fun x => hfi ?_, right_inv := fun y => hgi ?_,
            contMDiff_toFun := hsa, contMDiff_invFun := hsb }, ha⟩
  · rw [hb, ha, Ψ.symm_apply_apply]
  · rw [ha, hb, Ψ.apply_symm_apply]

end HodgeAtoms
