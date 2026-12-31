module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

theorem regularSpecialization_affineLiftOpen {T E P : Scheme.{u}} (m : T ⟶ E) (g : E ⟶ P)
    [IsClosedImmersion (m ≫ g)] (x : T) :
    ∃ (U : T.Opens) (V : E.Opens) (h : U ≤ m ⁻¹ᵁ V), x ∈ U ∧ IsAffine V ∧ IsClosedImmersion (m.resLE V U h) := by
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
  have : IsAffine V₀ := hV₀
  have hsV : IsSeparated (g.resLE W V hVW) := by
    have : IsSeparated (g.resLE W V hVW ≫ Limits.terminal.from _) := by
      rw [show g.resLE W V hVW ≫ Limits.terminal.from _ =
        E.homOfLE (inf_le_left : V ≤ V₀) ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
      infer_instance
    exact IsSeparated.of_comp (g.resLE W V hVW) (Limits.terminal.from _)
  have : IsClosedImmersion (m.resLE V U hUV ≫ g.resLE W V hVW) := by
    rw [Scheme.Hom.resLE_comp_resLE, Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have cl := IsClosedImmersion.of_comp (m.resLE V U hUV) (g.resLE W V hVW)
  have e : U = m ⁻¹ᵁ V := le_antisymm hUV (fun t ht => by
    change (m ≫ g) t ∈ W
    rw [Scheme.Hom.comp_apply]
    exact ht.2)
  obtain ⟨Z,hZ,hxZ,hZV⟩ := exists_isAffineOpen_mem_and_subset (show m x ∈ V from hUV hxW)
  let D := m ⁻¹ᵁ Z
  have hDU : D ≤ U := by rw [e]; exact fun _ ht => hZV ht
  refine ⟨D,Z,le_rfl,hxZ,hZ,?_⟩
  have sq : IsPullback (m.resLE Z D le_rfl) (T.homOfLE hDU) (E.homOfLE hZV)
      (m.resLE V U hUV) := by
    refine IsPullback.of_bot (v₂₁ := U.ι) (v₂₂ := V.ι) (h₃₁ := m) ?_ ?_ ?_
    · rw [Scheme.homOfLE_ι T hDU, Scheme.homOfLE_ι E (U := Z) (V := V) hZV]
      unfold D
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact isPullback_morphismRestrict m Z
    · apply (cancel_mono V.ι).mp
      rw [Category.assoc,Scheme.homOfLE_ι E (U := Z) (V := V) hZV,Scheme.Hom.resLE_comp_ι m (U := Z) (V := D) le_rfl,
        Category.assoc,Scheme.Hom.resLE_comp_ι m hUV,← Category.assoc,Scheme.homOfLE_ι T hDU]
    · have aux : ∀ (O : T.Opens) (he : O = m ⁻¹ᵁ V),
          IsPullback (m.resLE V O he.le) O.ι V.ι m := by
        rintro _ rfl
        rw [Scheme.Hom.resLE_eq_morphismRestrict]
        exact isPullback_morphismRestrict m V
      exact aux U e
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip cl
end HodgeAtoms.Stack
