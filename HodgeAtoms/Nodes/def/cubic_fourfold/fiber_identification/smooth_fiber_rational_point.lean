module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- Let `K` be a field, `f : X ⟶ Y` a morphism of schemes and `b : Spec K ⟶ Y` a section of a
morphism `s : Y ⟶ Spec K`. Then the base change of `f` along `b` is smooth if and only if the
fiber of `f` over the residue field of the image point of `b` is smooth. -/
@[blueprint "def.cubic_fourfold.fiber_identification.smooth_fiber_rational_point"]
theorem smooth_pullback_snd_iff_fiber_of_section {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (s : Y ⟶ Spec (CommRingCat.of K)) (b : Spec (CommRingCat.of K) ⟶ Y)
    (hb : b ≫ s = 𝟙 _) :
    Smooth (pullback.snd f b) ↔
      Smooth (f.fiberToSpecResidueField (b (IsLocalRing.closedPoint K))) := by
  let y : Y := b (IsLocalRing.closedPoint K)
  let k := Y.fromSpecResidueField y
  let r : Y.residueField y ⟶ CommRingCat.of K :=
    Y.descResidueField (Scheme.stalkClosedPointTo b)
  have hbr : Spec.map r ≫ k = b :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y b
  obtain ⟨t, ht⟩ : ∃ t : CommRingCat.of K ⟶ Y.residueField y, Spec.map t = k ≫ s :=
    ⟨Spec.preimage (k ≫ s), Spec.map_preimage _⟩
  have hrt : t ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ht, ← Category.assoc, hbr, hb, Spec.map_id]
  have hbij : Function.Bijective r.hom :=
    ⟨r.hom.injective, fun x => ⟨t.hom x, by
      simpa using congrArg (fun φ => φ.hom x) hrt⟩⟩
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective r).2 hbij
  let E : pullback f b ⟶ pullback f k :=
    pullback.map f b f k (𝟙 _) (Spec.map r) (𝟙 _) (by simp) (by simp [hbr])
  have : IsIso E := by
    dsimp only [E]
    infer_instance
  have hE : E ≫ pullback.snd f k = pullback.snd f b ≫ Spec.map r := by
    simp [E]
  change _ ↔ Smooth (pullback.snd f k)
  constructor
  · intro _
    have hk : pullback.snd f k = inv E ≫ pullback.snd f b ≫ Spec.map r := by
      rw [← hE, IsIso.inv_hom_id_assoc]
    rw [hk]
    infer_instance
  · intro _
    have hsnd : pullback.snd f b = E ≫ pullback.snd f k ≫ inv (Spec.map r) := by
      rw [← Category.assoc, hE, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hsnd]
    infer_instance

end HodgeAtoms
