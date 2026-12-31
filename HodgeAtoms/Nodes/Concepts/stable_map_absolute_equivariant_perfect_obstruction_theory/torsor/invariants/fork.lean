module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

public section

open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ E} {H : E ⥤ C}
  (A : F ⊣ G) (B : T ⊣ H) {L U : D ⥤ E}
  (α : T ≅ F ⋙ L) (θ : F ⋙ L ≅ F ⋙ U) {M : D} (e : L.obj M ≅ U.obj M)

set_option backward.isDefEq.respectTransparency false

/-- A map into the direct image equalizes the adjoints of the two faces
precisely when the corresponding map upstairs respects the identification. -/
theorem invariantAdjointFork {W : C} (t : W ⟶ G.obj M) :
    let x := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ L.map (A.counit.app M) ≫ e.hom)
    let y := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ θ.hom.app (G.obj M) ≫ U.map (A.counit.app M))
    let w := (A.homEquiv W M).symm t
    t ≫ x = t ≫ y ↔ L.map w ≫ e.hom = θ.hom.app W ≫ U.map w := by
  dsimp only [Functor.id_obj]
  rw [← B.homEquiv_naturality_left, ← B.homEquiv_naturality_left,
    (B.homEquiv W (U.obj M)).injective.eq_iff]
  simp only [← Category.assoc (T.map t) (α.hom.app _), α.hom.naturality, Category.assoc]
  rw [cancel_epi]
  have h := θ.hom.naturality t
  dsimp only [Functor.comp_map] at h ⊢
  rw [← Category.assoc _ (θ.hom.app _), h, A.homEquiv_symm_apply]
  simp only [Functor.map_comp, Category.assoc]

/-- The evaluation from the pullback of the invariant equalizer is compatible
and universal for compatible maps from pullbacks. -/
theorem invariantEvaluationEqualizer [HasEqualizers C] :
    let x := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ L.map (A.counit.app M) ≫ e.hom)
    let y := B.homEquiv _ _ (α.hom.app (G.obj M) ≫ θ.hom.app (G.obj M) ≫ U.map (A.counit.app M))
    let N := equalizer x y
    let j := (A.homEquiv N M).symm (equalizer.ι x y)
    L.map j ≫ e.hom = θ.hom.app N ≫ U.map j ∧
    ∀ (W : C) (w : F.obj W ⟶ M),
      L.map w ≫ e.hom = θ.hom.app W ≫ U.map w →
      ∃ f : W ⟶ N, F.map f ≫ j = w := by
  intro x y N j
  refine ⟨(invariantAdjointFork A B α θ e (equalizer.ι x y)).mp (equalizer.condition x y), ?_⟩
  intro W w hw
  have ht : A.homEquiv W M w ≫ x = A.homEquiv W M w ≫ y := by
    apply (invariantAdjointFork A B α θ e _).mpr
    simpa only [Equiv.symm_apply_apply] using hw
  refine ⟨equalizer.lift _ ht, ?_⟩
  dsimp only [j, N]
  rw [← A.homEquiv_naturality_left_symm, equalizer.lift_ι, Equiv.symm_apply_apply]

end HodgeAtoms
