module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.etale_section
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.refine_ambient

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Refine a centre étale locally in the first ambient and extend its map to the smooth
comparison chart. The result is Cartesian over the first centre and retains the test point. -/
theorem coneSpecialization_commonAmbient {X Y Z V T : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (i : Z ⟶ X) [IsClosedImmersion i] (p : V ⟶ Z) [Etale p]
    (r : Y ⟶ X) [Smooth r] (s : V ⟶ Y) (hs : s ≫ r = p ≫ i)
    [IsLocalRing Γ(T, ⊤)] [IsAffine T] (x : T ⟶ V) :
    ∃ (B : CommRingCat.{0}) (W : Scheme.{0}) (f : Spec B ⟶ X) (_ : Etale f)
      (j : W ⟶ Spec B) (_ : IsClosedImmersion j)
      (u : W ⟶ V) (_ : IsOpenImmersion u) (y : T ⟶ W) (h : Spec B ⟶ Y),
      IsPullback j (u ≫ p) f i ∧ h ≫ r = f ∧ j ≫ h = u ≫ s ∧ y ≫ u = x := by
  obtain ⟨A, a, ea, u, ou, y, hu, hy⟩ := coneSpecialization_refineAmbient i p x
  let j := pullback.fst a i
  let b := pullback.fst a r
  let c := pullback.snd a r
  have h : j ≫ a = (u ≫ s) ≫ r := by
    rw [Category.assoc, hs, ← Category.assoc, hu]
    exact pullback.condition
  let t := pullback.lift j (u ≫ s) h
  have : IsAffine (pullback a r) := by infer_instance
  let e := (pullback a r).isoSpec
  have hv : (t ≫ e.hom) ≫ e.inv ≫ b = j := by simp [t, b]
  obtain ⟨B, f, ef, l, w, hl, hw, sq⟩ :=
    coneSpecialization_etaleSection j (e.inv ≫ b) (t ≫ e.hom) hv
  have : IsClosedImmersion w := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    sq.flip (inferInstance : IsClosedImmersion j)
  refine ⟨B, pullback a i, f ≫ a, inferInstance, w, inferInstance, u, ou, y,
    l ≫ e.inv ≫ c, ?_, ?_, ?_, hy⟩
  · rw [hu]
    simpa only [Category.id_comp] using sq.paste_vert (IsPullback.of_hasPullback a i)
  · rw [← hl, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (fun m => l ≫ e.inv ≫ m) (pullback.condition (f := a) (g := r)).symm
  · rw [← Category.assoc, hw, Category.assoc, Iso.hom_inv_id_assoc]
    exact pullback.lift_snd _ _ _

end HodgeAtoms.Stack
