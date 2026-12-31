module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

universe u

/-- **A sectioned affine neighbourhood.** Let `δ` be a section of `π : G ⟶ S` and `V₀` an affine
open of `G` over an affine open `B` of `S`, containing `δ s`. Then there is a basic open `V₁` of
`V₀` inside any given neighbourhood of `δ s`, containing `δ s`, such that the preimage of `V₁`
under `δ` is affine and `π` maps `V₁` into it. -/
theorem exists_basicOpen_sectioned {S G : Scheme.{u}} (π : G ⟶ S) (δ : S ⟶ G)
    (hδ : δ ≫ π = 𝟙 S) (s : S) {V₀ : G.Opens} (hV₀ : IsAffineOpen V₀) (hs : δ s ∈ V₀)
    {B : S.Opens} (hB : IsAffineOpen B) (hVB : V₀ ≤ π ⁻¹ᵁ B) (W₀ : G.Opens) (hW₀ : δ s ∈ W₀) :
    ∃ g : Γ(G, V₀), δ s ∈ G.basicOpen g ∧ G.basicOpen g ≤ W₀ ∧
      IsAffineOpen (δ ⁻¹ᵁ G.basicOpen g) ∧ G.basicOpen g ≤ π ⁻¹ᵁ (δ ⁻¹ᵁ G.basicOpen g) := by
  have hπδ : ∀ x, π (δ x) = x := fun x => congrArg (fun φ => φ x) hδ
  obtain ⟨f, hfW, hsf⟩ := hV₀.exists_basicOpen_le (V := W₀) ⟨δ s, hW₀⟩ hs
  have hsB : s ∈ B := by
    have h1 : π (δ s) ∈ B := hVB hs
    rwa [hπδ] at h1
  obtain ⟨c, hcle, hsc⟩ := hB.exists_basicOpen_le (V := δ ⁻¹ᵁ G.basicOpen f) ⟨s, hsf⟩ hsB
  have hfV : G.basicOpen f ≤ V₀ := G.basicOpen_le f
  have hV1 : G.basicOpen (f * π.appLE B V₀ hVB c) = G.basicOpen f ⊓ π ⁻¹ᵁ S.basicOpen c := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans hfV) inf_le_right))
  have hδ1 : δ ⁻¹ᵁ G.basicOpen (f * π.appLE B V₀ hVB c) = S.basicOpen c := by
    rw [hV1]
    refine le_antisymm (fun x hx => ?_) (fun x hx => ⟨hcle hx, ?_⟩)
    · have h1 : π (δ x) ∈ S.basicOpen c := hx.2
      rwa [hπδ] at h1
    · change π (δ x) ∈ S.basicOpen c
      rwa [hπδ]
  refine ⟨f * π.appLE B V₀ hVB c, ?_, ?_, ?_, ?_⟩
  · rw [hV1]
    exact ⟨hsf, by
      change π (δ s) ∈ S.basicOpen c
      rwa [hπδ]⟩
  · rw [hV1]
    exact inf_le_left.trans hfW
  · rw [hδ1]
    exact hB.basicOpen c
  · rw [hδ1, hV1]
    exact inf_le_right
end HodgeAtoms
