module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

public section

open AlgebraicGeometry
open CategoryTheory

/-- For a morphism of schemes `h : X ⟶ Y`, the union `U` of all opens `V` of `Y` over which
`h` restricts to an isomorphism is open (it is an element of `Y.Opens`, with underlying set the
union), `h` restricts to an isomorphism over `U`, and `U` contains every such `V`. Hence `U` is
the maximal open over which `h` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.codimension_one_isomorphism.maximal_isomorphism_locus"]
theorem HodgeAtoms.maximal_isomorphism_locus {X Y : Scheme} (h : X ⟶ Y) :
    ((sSup {V : Y.Opens | IsIso (h ∣_ V)} : Y.Opens) : Set Y) =
        ⋃ V ∈ {V : Y.Opens | IsIso (h ∣_ V)}, (V : Set Y) ∧
      IsIso (h ∣_ sSup {V : Y.Opens | IsIso (h ∣_ V)}) ∧
      ∀ V : Y.Opens, IsIso (h ∣_ V) → V ≤ sSup {V : Y.Opens | IsIso (h ∣_ V)} := by
  set S := {V : Y.Opens | IsIso (h ∣_ V)} with hS
  set U : Y.Opens := sSup S with hU
  refine ⟨by simp [U], ?_, fun V hV => le_sSup hV⟩
  have key : MorphismProperty.isomorphisms Scheme (h ∣_ U) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme) (f := h ∣_ U)
      (fun s : S => U.ι ⁻¹ᵁ s.1) ?_ ?_
    · apply U.ι.image_injective
      dsimp only
      rw [Scheme.Hom.image_iSup, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
      simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      apply le_antisymm
      · exact iSup_le fun s => inf_le_left
      · refine (sSup_le fun V hV => ?_ : sSup S ≤ _)
        exact le_iSup_of_le (f := fun s : S => U ⊓ s.1) ⟨V, hV⟩ (le_inf (le_sSup hV) le_rfl)
    · intro s
      have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ s.1) = s.1 := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact inf_eq_right.mpr (le_sSup s.2)
      refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict h U (U.ι ⁻¹ᵁ s.1) ≪≫ morphismRestrictEq h heq)).mpr ?_
      exact s.2
  exact key
