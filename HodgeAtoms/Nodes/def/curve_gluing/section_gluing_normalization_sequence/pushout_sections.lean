module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u v w

/-- In a cartesian square, an isomorphism at the last corner may be moved from one of the two maps
into that corner to the other. -/
theorem isPullback_move_iso {C : Type u} [Category.{v} C] {A B D E F : C} {f : A ⟶ B} {g : A ⟶ D}
    {h : B ⟶ E} {k : D ⟶ F} {t : E ⟶ F} {t' : F ⟶ E} (ht : t ≫ t' = 𝟙 E) (ht' : t' ≫ t = 𝟙 F)
    (H : IsPullback f g (h ≫ t) k) : IsPullback f g h (k ≫ t') := by
  let e : F ≅ E := ⟨t', t, ht', ht⟩
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · simp
  · simp
  · change (h ≫ t) ≫ t' = 𝟙 _ ≫ h
    rw [Category.assoc, ht, Category.comp_id, Category.id_comp]
  · change k ≫ t' = 𝟙 _ ≫ k ≫ t'
    rw [Category.id_comp]

/-- The functions on an open of a pushout of two closed immersions are the pairs of functions on
its two preimages which agree on the common closed subscheme. -/
theorem isPullback_app_of_isPushout {Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    (h : IsPushout i j a b) (U : P.Opens) (e : i ⁻¹ᵁ (a ⁻¹ᵁ U) = j ⁻¹ᵁ (b ⁻¹ᵁ U)) :
    IsPullback (a.app U) (b.app U) (i.app (a ⁻¹ᵁ U))
      (j.app (b ⁻¹ᵁ U) ≫ Z.presheaf.map (eqToHom e).op) := by
  have H := (Stacks.AlgebraicGeometry.structureSheaf_isPullback_of_isPushout_of_isAffineHom h U).flip
  have h1 : Z.presheaf.map (eqToHom e).op =
      eqToHom (congrArg (fun V : Z.Opens => Γ(Z, V)) e.symm) := by
    rw [eqToHom_op, eqToHom_map]
  rw [h1]
  refine isPullback_move_iso ?_ ?_ H
  · rw [eqToHom_trans, eqToHom_refl]
  · rw [eqToHom_trans, eqToHom_refl]

end HodgeAtoms
