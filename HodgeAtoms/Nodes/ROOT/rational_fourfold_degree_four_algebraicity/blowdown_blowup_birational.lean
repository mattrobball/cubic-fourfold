module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Noetherian
import Hironaka.Scheme.BlowUp.Composite
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Hironaka.Scheme.BlowUp.Transform
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUp.Defs
import Hironaka.Scheme.BlowUp.Glue.Global

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A blowup along a proper center is birational. -/
@[blueprint "blowdown_blowup_birational"]
theorem blowdown_blowup_birational
    (V W : Scheme.{u}) [IsIntegral V] [IsLocallyNoetherian V]
    (C : V.IdealSheafData) (b : W ⟶ V) (hC : C.support ≠ ⊤)
    (e : W ≅ C.blowUp) (he : e.hom ≫ C.blowUpπ = b) :
    Scheme.BirationalOver b (𝟙 V) := by
  let U : V.Opens := C.support.compl
  have hTarget : Dense (U : Set V) := by
    apply U.isOpen.dense
    change (C.support.compl : Set V).Nonempty
    by_contra h
    exact hC (by simpa using Set.not_nonempty_iff_eq_empty.mp h)
  have : IsIso (b ∣_ U) := by
    have hLift : IsIso (e.hom ∣_ (C.blowUpπ ⁻¹ᵁ U)) := inferInstance
    have hBlowup := Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support C
    rw [← he, morphismRestrict_comp]
    exact IsIso.comp_isIso' hLift hBlowup
  have hSource : Dense ((b ⁻¹ᵁ U : W.Opens) : Set W) := by
    let : IsLocallyNoetherian C.blowUp := Scheme.IdealSheafData.blowUp.isLocallyNoetherian C
    let : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion e.hom
    have hExceptional : (C.comap b).IsInvertible := by
      rw [← he, Scheme.IdealSheafData.comap_comp]
      exact Scheme.IdealSheafData.IsInvertible.comap_of_isOpenImmersion e.hom
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π C)
    -- Saturation by the invertible exceptional ideal leaves the zero ideal unchanged.
    have hClosure := Scheme.IdealSheafData.coe_support_saturate (⊥ : W.IdealSheafData) (C.comap b)
    rw [Scheme.IdealSheafData.saturate_bot_of_isInvertible hExceptional,
      Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top,
      ← Set.compl_eq_univ_sdiff, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage]
      at hClosure
    exact dense_iff_closure_eq.mpr hClosure.symm
  refine ⟨⟨b ⁻¹ᵁ U, hSource, U, hTarget, asIso (b ∣_ U)⟩, ?_⟩
  change (b ∣_ U) ≫ U.ι ≫ 𝟙 V = (b ⁻¹ᵁ U).ι ≫ b
  rw [Category.comp_id, morphismRestrict_ι]

end HodgeAtoms
