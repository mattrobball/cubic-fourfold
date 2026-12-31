module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Shrink an ambient scheme so that a flat open test covers its entire closed
fibre. A function vanishing on the test then vanishes on that closed fibre. -/
theorem etale_shrink_vanishing {W Z V : Scheme.{u}} (j : Z ⟶ V) [IsClosedImmersion j]
    (e : W ⟶ Z) [Flat e] (he : IsOpenMap e) (x : Γ(V, ⊤))
    (hx : (e ≫ j).appTop x = 0) :
    ∃ O : V.Opens, (∀ w : W, j (e w) ∈ O) ∧
      (j ∣_ O).appTop (O.ι.appTop x) = 0 := by
  let c := IsClosedImmersion.isClosedEmbedding j
  let O : V.Opens := ⟨(j '' (Set.range e)ᶜ)ᶜ, (c.isClosedMap _ he.isOpen_range.isClosed_compl).isOpen_compl⟩
  have h : ∀ z : Z, j z ∈ O ↔ z ∈ Set.range e := by
    intro z
    change z ∈ j ⁻¹' (j '' (Set.range e)ᶜ)ᶜ ↔ _
    rw [Set.preimage_compl, Set.preimage_image_eq _ c.injective, compl_compl]
  refine ⟨O, fun w => (h _).mpr ⟨w, rfl⟩, ?_⟩
  let T := j ⁻¹ᵁ O
  have : Surjective (e ∣_ T) := by
    constructor
    intro z
    obtain ⟨w, hw⟩ := (h z.val).mp z.property
    refine ⟨⟨w, show e w ∈ T from hw.symm ▸ z.property⟩, ?_⟩
    apply Subtype.ext
    exact (congrArg (fun f : (e ⁻¹ᵁ T).toScheme ⟶ Z =>
      f ⟨w, show e w ∈ T from hw.symm ▸ z.property⟩) (morphismRestrict_ι e T)).trans hw
  apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective (e ∣_ T)
  rw [map_zero, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hx, map_zero]

end HodgeAtoms.Stack
