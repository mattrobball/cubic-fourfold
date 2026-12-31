module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- An étale map into the common curve induces an étale lift into the base change of an étale model. -/
theorem bigJFixed_smooth_lift_etale {T Z D R X P : Scheme.{0}}
    {m : Z ⟶ D} {r : Z ⟶ R} {s : D ⟶ X} {f : R ⟶ X}
    (h : IsPullback m r s f) (k : T ⟶ D) [Etale k] {q : T ⟶ X} (hk : k ≫ s = q)
    {u : P ⟶ Z} [Etale u] {i : P ⟶ T} (hi : u ≫ m = i ≫ k)
    (he : i ≫ q = (u ≫ r) ≫ f) : Etale (pullback.lift i (u ≫ r) he) := by
  let l := h.lift (pullback.fst q f ≫ k) (pullback.snd q f)
    (by rw [Category.assoc,hk,pullback.condition])
  have hl : IsPullback (pullback.fst q f) l k m := by
    apply IsPullback.of_bot _ (h.lift_fst _ _ _).symm h
    rw [show l ≫ r = pullback.snd q f from h.lift_snd _ _ _, hk]
    exact IsPullback.of_hasPullback _ _
  have el : Etale l := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hl inferInstance
  have e : pullback.lift i (u ≫ r) he ≫ l = u := by
    apply h.hom_ext
    · rw [Category.assoc,← hl.w,← Category.assoc,pullback.lift_fst,hi]
    · rw [Category.assoc,show l ≫ r = pullback.snd q f from h.lift_snd _ _ _,pullback.lift_snd]
  have : Etale (pullback.lift i (u ≫ r) he ≫ l) := e.symm ▸ ‹Etale u›
  exact Etale.of_comp _ l

end HodgeAtoms.Stack
