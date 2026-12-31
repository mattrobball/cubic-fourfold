module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- An equalizing monomorphism through which the equalizer inclusion factors
necessarily has the same image as that inclusion. -/
theorem isIso_of_equalizer_factor {C J : Type*} [Category* C] [Category* J]
    [HasEqualizers C] [HasEqualizers J] (V : C ⥤ J) [PreservesFiniteLimits V]
    {X Y : C} (x y : X ⟶ Y) {N M : J} (i : N ≅ V.obj (equalizer x y))
    (j : N ⟶ M) (t : M ⟶ V.obj X) [Mono t] (ht : t ≫ V.map x = t ≫ V.map y)
    (hj : j ≫ t = i.hom ≫ V.map (equalizer.ι x y)) : IsIso j := by
  let k := equalizer.lift t ht ≫ (PreservesEqualizer.iso V x y).inv ≫ i.inv
  have hk : k ≫ j = 𝟙 _ := by
    rw [← cancel_mono t, Category.assoc, hj, Category.id_comp]
    simp only [k, Category.assoc, Iso.inv_hom_id_assoc, PreservesEqualizer.iso_inv_ι, equalizer.lift_ι]
  have hm : Mono j := mono_of_mono_fac hj
  exact ⟨k, by rw [← cancel_mono j, Category.assoc, hk, Category.comp_id, Category.id_comp], hk⟩

/-- A chart map equalizes the transposes of the two kernel-pair faces. -/
def InvariantFacesEqual {C D E J : Type*}
    [Category* C] [Category* D] [Category* E] [Category* J]
    {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
    (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
    (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)
    (S : D ⥤ J) (V : C ⥤ J)
    (t : S.obj M ⟶ V.obj (G.obj M)) : Prop :=
      let x := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ L.map (A.counit.app M) ≫ e.hom)
      let y := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ θ.hom.app (G.obj M) ≫ U.map (A.counit.app M))
      t ≫ V.map x = t ≫ V.map y

/-- To identify the evaluation on a chart, it suffices to extend local sections
monomorphically into invariant sections and recover the transpose of every
compatible map by this extension. -/
theorem invariantEvalIso_of_extension {C D E J : Type*}
    [Category* C] [Category* D] [Category* E] [Category* J]
    [HasEqualizers C] [HasEqualizers J]
    {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
    (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
    (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)
    (S : D ⥤ J) (V : C ⥤ J) [PreservesFiniteLimits V] (i : F ⋙ S ≅ V)
    (t : S.obj M ⟶ V.obj (G.obj M)) [Mono t]
    (ht : InvariantFacesEqual A B α θ e S V t)
    (hj : ∀ (N : C) (j : F.obj N ⟶ M),
      L.map j ≫ e.hom = θ.hom.app N ≫ U.map j →
      S.map j ≫ t = i.hom.app N ≫ V.map (A.homEquiv N M j)) :
    InvariantEvalIso A B α θ e S := by
  unfold InvariantFacesEqual at ht
  unfold InvariantEvalIso
  intro x y
  refine isIso_of_equalizer_factor V x y (i.app _) _ t ht ?_
  have h := hj (equalizer x y) _ (invariantEvaluationEqualizer A B α θ e).1
  rw [Equiv.apply_symm_apply] at h
  exact h

end HodgeAtoms
