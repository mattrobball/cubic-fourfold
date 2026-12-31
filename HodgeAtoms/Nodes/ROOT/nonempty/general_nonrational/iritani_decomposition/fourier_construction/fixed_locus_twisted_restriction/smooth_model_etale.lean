module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Base change of an étale model followed by a relative étale lift is étale. -/
theorem bigJFixed_smooth_model_etale {T Z D R X B : Scheme.{0}}
    {m : Z ⟶ D} {r : Z ⟶ R} {s : D ⟶ X} {f : R ⟶ X}
    (h : IsPullback m r s f) (ψ : T ⟶ D) [Etale ψ]
    (i : B ⟶ T) (u : B ⟶ R) (hi : i ≫ ψ ≫ s = u ≫ f)
    (he : Etale (pullback.lift i u hi)) {k : B ⟶ Z} (hm : k ≫ m = i ≫ ψ) (hr : k ≫ r = u) :
    Etale k := by
  let l := h.lift (pullback.fst (ψ ≫ s) f ≫ ψ) (pullback.snd (ψ ≫ s) f)
    (by rw [Category.assoc,pullback.condition])
  have hl : IsPullback (pullback.fst (ψ ≫ s) f) l ψ m := by
    apply IsPullback.of_bot _ (h.lift_fst _ _ _).symm h
    rw [show l ≫ r = pullback.snd (ψ ≫ s) f from h.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have el : Etale l := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hl inferInstance
  have e : pullback.lift i u hi ≫ l = k := by
    apply h.hom_ext
    · rw [Category.assoc,← hl.w,← Category.assoc,pullback.lift_fst,hm]
    · rw [Category.assoc,show l ≫ r = pullback.snd (ψ ≫ s) f from h.lift_snd _ _ _,pullback.lift_snd,hr]
  rw [← e]
  infer_instance

end HodgeAtoms
