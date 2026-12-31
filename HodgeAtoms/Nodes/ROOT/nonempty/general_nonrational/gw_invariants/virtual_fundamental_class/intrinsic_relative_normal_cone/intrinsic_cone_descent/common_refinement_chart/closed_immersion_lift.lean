module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

universe u

/-- A lift of a closed immersion through any morphism of schemes is, locally on the source and
after shrinking the target, again a closed immersion. -/
@[blueprint "HodgeAtoms.exists_isClosedImmersion_resLE_of_comp"]
theorem exists_isClosedImmersion_resLE_of_comp {T E P : Scheme.{u}} (m : T ⟶ E) (g : E ⟶ P)
    [IsClosedImmersion (m ≫ g)] (x : T) :
    ∃ (U : T.Opens) (V : E.Opens) (h : U ≤ m ⁻¹ᵁ V), x ∈ U ∧ IsClosedImmersion (m.resLE V U h) := by
  obtain ⟨V₀, hV₀, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (show m x ∈ (⊤ : E.Opens) from trivial)
  obtain ⟨W', hW', hW'eq⟩ := ((IsClosedImmersion.isClosedEmbedding (m ≫ g)).isInducing.isOpen_iff).mp
    (m ⁻¹ᵁ V₀).isOpen
  have hxW' : (m ≫ g) x ∈ (⟨W', hW'⟩ : P.Opens) := by
    have : x ∈ (m ≫ g) ⁻¹' W' := by rw [hW'eq]; exact hx₀
    exact this
  obtain ⟨W, -, hxW, hWW'⟩ := exists_isAffineOpen_mem_and_subset hxW'
  let U : T.Opens := (m ≫ g) ⁻¹ᵁ W
  have hU₀ : U ≤ m ⁻¹ᵁ V₀ := by
    intro t ht
    have : t ∈ (m ≫ g) ⁻¹' W' := hWW' ht
    rw [hW'eq] at this
    exact this
  let V : E.Opens := V₀ ⊓ g ⁻¹ᵁ W
  have hUV : U ≤ m ⁻¹ᵁ V := fun t ht => ⟨hU₀ ht, by
    have h1 : (m ≫ g) t ∈ W := ht
    rw [Scheme.Hom.comp_apply] at h1
    exact h1⟩
  have hVW : V ≤ g ⁻¹ᵁ W := inf_le_right
  haveI : IsAffine V₀ := hV₀
  haveI hsV : IsSeparated (g.resLE W V hVW) := by
    haveI : IsSeparated (g.resLE W V hVW ≫ Limits.terminal.from _) := by
      rw [show g.resLE W V hVW ≫ Limits.terminal.from _ =
        E.homOfLE (inf_le_left : V ≤ V₀) ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
      infer_instance
    exact IsSeparated.of_comp (g.resLE W V hVW) (Limits.terminal.from _)
  haveI : IsClosedImmersion (m.resLE V U hUV ≫ g.resLE W V hVW) := by
    rw [Scheme.Hom.resLE_comp_resLE, Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  exact ⟨U, V, hUV, hxW, IsClosedImmersion.of_comp (m.resLE V U hUV) (g.resLE W V hVW)⟩

end HodgeAtoms
