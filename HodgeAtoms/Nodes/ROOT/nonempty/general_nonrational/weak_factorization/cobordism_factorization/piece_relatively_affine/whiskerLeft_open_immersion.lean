module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Products with an open immersion

For an open immersion `κ : P ⟶ X` over `S`, the product `G ◁ κ` is an open immersion whose image is
the preimage of the image of `κ` under the second projection.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

universe u

/-- Acting on the second factor of a product is a pullback along the second projection. -/
theorem isPullback_whiskerLeft_snd {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) {P X : C} (κ : P ⟶ X) : IsPullback (G ◁ κ) (snd G P) (snd G X) κ := by
  refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk (G ◁ κ) (snd G P) (whiskerLeft_snd _ _))
    (Limits.PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst G X) s.snd) (fun s => ?_)
      (fun s => lift_snd _ _) (fun s m h1 h2 => ?_))
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [s.condition]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← h1, Category.assoc, whiskerLeft_fst]
    · rw [lift_snd, h2]

/-- For an open immersion `κ` over `S`, `G ◁ κ` is an open immersion onto the preimage of its
image under the second projection. -/
theorem whiskerLeft_isOpenImmersion_range {S : Scheme.{u}} (G : Over S) {P X : Over S}
    (κ : P ⟶ X) [IsOpenImmersion κ.left] :
    IsOpenImmersion (G ◁ κ).left ∧
      ∀ z : (G ⊗ X).left, (snd G X).left z ∈ Set.range κ.left → ∃ c, (G ◁ κ).left c = z := by
  have sq := (isPullback_whiskerLeft_snd G κ).map (Over.forget S)
  change IsPullback (G ◁ κ).left (snd G P).left (snd G X).left κ.left at sq
  refine ⟨MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance,
    fun z ⟨p, hp⟩ => ?_⟩
  obtain ⟨c, hc, -⟩ := Scheme.exists_preimage_of_isPullback sq z p hp.symm
  exact ⟨c, hc⟩

end HodgeAtoms
