module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_ambient

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Lift the chosen comparison of centres to the smooth ambient parameter scheme,
without an affineness assumption on that scheme. -/
theorem coneSpecialization_affineCompare {X Y Z V : Scheme.{0}} [IsAffine X]
    (i : Z ⟶ X) [IsClosedImmersion i] (p : V ⟶ Z) [Etale p]
    (r : Y ⟶ X) [Smooth r] (s : V ⟶ Y) (hs : s ≫ r = p ≫ i)
    {L : Type} [Field L] (x : Spec (.of L) ⟶ V) :
    ∃ (B : CommRingCat.{0}) (W : Scheme.{0}) (f : Spec B ⟶ X) (_ : Etale f)
      (j : W ⟶ Spec B) (_ : IsClosedImmersion j)
      (u : W ⟶ V) (_ : IsOpenImmersion u) (y : Spec (.of L) ⟶ W) (h : Spec B ⟶ Y),
      IsPullback j (u ≫ p) f i ∧ h ≫ r = f ∧ j ≫ h = u ≫ s ∧ y ≫ u = x := by
  let T := Spec (CommRingCat.of L)
  have : IsLocalRing Γ(T, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of L)).symm.commRingCatIsoToRingEquiv.isLocalRing
  let t := Classical.arbitrary T
  let C := Y.affineOpenCover
  let a := C.f (C.idx ((x ≫ s) t))
  have hr : Set.range (x ≫ s) ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z t]
    exact C.covers _
  let w := IsOpenImmersion.lift a (x ≫ s) hr
  let x' := pullback.lift x w (IsOpenImmersion.lift_fac a (x ≫ s) hr).symm
  let v := pullback.fst s a
  let l := pullback.snd s a
  have hl : l ≫ a ≫ r = (v ≫ p) ≫ i := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, hs, Category.assoc]
  obtain ⟨B, W, f, ef, j, cj, u, ou, y, h, sq, eh, ej, ey⟩ :=
    coneSpecialization_commonAmbient i (v ≫ p) (a ≫ r) l hl x'
  refine ⟨B, W, f, ef, j, cj, u ≫ v, inferInstance, y, h ≫ a, ?_, ?_, ?_, ?_⟩
  · rwa [Category.assoc]
  · rwa [Category.assoc]
  · rw [← Category.assoc, ej, Category.assoc, Category.assoc]
    exact congrArg (fun m => u ≫ m) (pullback.condition (f := s) (g := a)).symm
  · rw [← Category.assoc, ey]
    exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack
