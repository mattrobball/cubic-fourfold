module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Multifunctor
public import Mathlib.CategoryTheory.Localization.Bifunctor

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe u v w

/-- The first natural transformation whose component is the composite of the oplax
tensorators of two composable functors followed by the tensor product of the components
of a natural transformation out of their composite. -/
def schemeDerivedPullbackCompTensorNat₁ {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Lg : C ⥤ D} {Lh : D ⥤ E} {Lhg : C ⥤ E}
    [Lg.OplaxMonoidal] [Lh.OplaxMonoidal] [Lhg.OplaxMonoidal]
    (p : Lg ⋙ Lh ⟶ Lhg) :
    curriedTensorPost (Lg ⋙ Lh) ⟶ curriedTensorPre Lhg :=
  { app := fun X =>
      { app := fun Y =>
          Functor.OplaxMonoidal.δ (Lg ⋙ Lh) X Y ≫ (p.app X ⊗ₘ p.app Y)
        naturality := by
          intro Y Y' f
          let F := Lg ⋙ Lh
          have hnat_tensor :
              (F.obj X ◁ F.map f) ≫ (p.app X ⊗ₘ p.app Y') =
                (p.app X ⊗ₘ p.app Y) ≫ (Lhg.obj X ◁ Lhg.map f) := by
            rw [← id_tensorHom (F.obj X) (F.map f),
              ← id_tensorHom (Lhg.obj X) (Lhg.map f)]
            rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
            simp only [Category.id_comp, Category.comp_id]
            rw [p.naturality f]
          calc
            F.map (X ◁ f) ≫
                (Functor.OplaxMonoidal.δ F X Y' ≫ (p.app X ⊗ₘ p.app Y'))
              = (F.map (X ◁ f) ≫ Functor.OplaxMonoidal.δ F X Y') ≫
                  (p.app X ⊗ₘ p.app Y') := by
                  simp only [Category.assoc]
            _ = (Functor.OplaxMonoidal.δ F X Y ≫ (F.obj X ◁ F.map f)) ≫
                  (p.app X ⊗ₘ p.app Y') := by
                  rw [Functor.OplaxMonoidal.δ_natural_right F X f]
            _ = Functor.OplaxMonoidal.δ F X Y ≫
                  ((F.obj X ◁ F.map f) ≫ (p.app X ⊗ₘ p.app Y')) := by
                  simp only [Category.assoc]
            _ = Functor.OplaxMonoidal.δ F X Y ≫
                  ((p.app X ⊗ₘ p.app Y) ≫ (Lhg.obj X ◁ Lhg.map f)) := by
                  rw [hnat_tensor]
            _ = (Functor.OplaxMonoidal.δ F X Y ≫ (p.app X ⊗ₘ p.app Y)) ≫
                  (Lhg.obj X ◁ Lhg.map f) := by
                  simp only [Category.assoc] }
    naturality := by
      intro X X' f
      ext Y
      let F := Lg ⋙ Lh
      have hnat_tensor :
          (F.map f ▷ F.obj Y) ≫ (p.app X' ⊗ₘ p.app Y) =
            (p.app X ⊗ₘ p.app Y) ≫ (Lhg.map f ▷ Lhg.obj Y) := by
        rw [← tensorHom_id (F.map f) (F.obj Y),
          ← tensorHom_id (Lhg.map f) (Lhg.obj Y)]
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id]
        rw [p.naturality f]
      calc
        F.map (f ▷ Y) ≫
            (Functor.OplaxMonoidal.δ F X' Y ≫ (p.app X' ⊗ₘ p.app Y))
          = (F.map (f ▷ Y) ≫ Functor.OplaxMonoidal.δ F X' Y) ≫
              (p.app X' ⊗ₘ p.app Y) := by
              simp only [Category.assoc]
        _ = (Functor.OplaxMonoidal.δ F X Y ≫ (F.map f ▷ F.obj Y)) ≫
              (p.app X' ⊗ₘ p.app Y) := by
              rw [Functor.OplaxMonoidal.δ_natural_left F f Y]
        _ = Functor.OplaxMonoidal.δ F X Y ≫
              ((F.map f ▷ F.obj Y) ≫ (p.app X' ⊗ₘ p.app Y)) := by
              simp only [Category.assoc]
        _ = Functor.OplaxMonoidal.δ F X Y ≫
              ((p.app X ⊗ₘ p.app Y) ≫ (Lhg.map f ▷ Lhg.obj Y)) := by
              rw [hnat_tensor]
        _ = (Functor.OplaxMonoidal.δ F X Y ≫ (p.app X ⊗ₘ p.app Y)) ≫
              (Lhg.map f ▷ Lhg.obj Y) := by
              simp only [Category.assoc] }

/-- The second natural transformation whose component is the natural transformation out
of the composite followed by the oplax tensorator of the target composite. -/
def schemeDerivedPullbackCompTensorNat₂ {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Lg : C ⥤ D} {Lh : D ⥤ E} {Lhg : C ⥤ E}
    [Lg.OplaxMonoidal] [Lh.OplaxMonoidal] [Lhg.OplaxMonoidal]
    (p : Lg ⋙ Lh ⟶ Lhg) :
    curriedTensorPost (Lg ⋙ Lh) ⟶ curriedTensorPre Lhg :=
  { app := fun X =>
      { app := fun Y =>
          p.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ Lhg X Y
        naturality := by
          intro Y Y' f
          let F := Lg ⋙ Lh
          calc
            F.map (X ◁ f) ≫
                (p.app (X ⊗ Y') ≫ Functor.OplaxMonoidal.δ Lhg X Y')
              = (F.map (X ◁ f) ≫ p.app (X ⊗ Y')) ≫
                  Functor.OplaxMonoidal.δ Lhg X Y' := by
                  simp only [Category.assoc]
            _ = (p.app (X ⊗ Y) ≫ Lhg.map (X ◁ f)) ≫
                  Functor.OplaxMonoidal.δ Lhg X Y' := by
                  rw [p.naturality (X ◁ f)]
            _ = p.app (X ⊗ Y) ≫
                  (Lhg.map (X ◁ f) ≫ Functor.OplaxMonoidal.δ Lhg X Y') := by
                  simp only [Category.assoc]
            _ = p.app (X ⊗ Y) ≫
                  (Functor.OplaxMonoidal.δ Lhg X Y ≫
                    (Lhg.obj X ◁ Lhg.map f)) := by
                  rw [← Functor.OplaxMonoidal.δ_natural_right Lhg X f]
            _ = (p.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ Lhg X Y) ≫
                  (Lhg.obj X ◁ Lhg.map f) := by
                  simp only [Category.assoc] }
    naturality := by
      intro X X' f
      ext Y
      let F := Lg ⋙ Lh
      calc
        F.map (f ▷ Y) ≫
            (p.app (X' ⊗ Y) ≫ Functor.OplaxMonoidal.δ Lhg X' Y)
          = (F.map (f ▷ Y) ≫ p.app (X' ⊗ Y)) ≫
              Functor.OplaxMonoidal.δ Lhg X' Y := by
              simp only [Category.assoc]
        _ = (p.app (X ⊗ Y) ≫ Lhg.map (f ▷ Y)) ≫
              Functor.OplaxMonoidal.δ Lhg X' Y := by
              rw [p.naturality (f ▷ Y)]
        _ = p.app (X ⊗ Y) ≫
              (Lhg.map (f ▷ Y) ≫ Functor.OplaxMonoidal.δ Lhg X' Y) := by
              simp only [Category.assoc]
        _ = p.app (X ⊗ Y) ≫
              (Functor.OplaxMonoidal.δ Lhg X Y ≫
                (Lhg.map f ▷ Lhg.obj Y)) := by
              rw [← Functor.OplaxMonoidal.δ_natural_left Lhg f Y]
        _ = (p.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ Lhg X Y) ≫
              (Lhg.map f ▷ Lhg.obj Y) := by
              simp only [Category.assoc] }

/-- A transformation from a composite of oplax monoidal functors to an oplax monoidal functor
is compatible with the tensor comparisons as soon as it is so at the objects coming from a
category of which the source is a localization. -/
theorem oplax_comp_tensor_of_isLocalization {B : Type*} [Category* B]
    {C : Type u} {D : Type v} {E : Type w}
    [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {Lg : C ⥤ D} {Lh : D ⥤ E} {Lhg : C ⥤ E}
    [Lg.OplaxMonoidal] [Lh.OplaxMonoidal] [Lhg.OplaxMonoidal]
    (Q : B ⥤ C) (W : MorphismProperty B) [Q.IsLocalization W] [W.ContainsIdentities]
    (p : Lg ⋙ Lh ⟶ Lhg)
    (h : ∀ K M : B, Lh.map (Functor.OplaxMonoidal.δ Lg (Q.obj K) (Q.obj M)) ≫
        Functor.OplaxMonoidal.δ Lh (Lg.obj (Q.obj K)) (Lg.obj (Q.obj M)) ≫
          (p.app (Q.obj K) ⊗ₘ p.app (Q.obj M)) =
      p.app (Q.obj K ⊗ Q.obj M) ≫ Functor.OplaxMonoidal.δ Lhg (Q.obj K) (Q.obj M))
    (U V : C) :
    Lh.map (Functor.OplaxMonoidal.δ Lg U V) ≫
        Functor.OplaxMonoidal.δ Lh (Lg.obj U) (Lg.obj V) ≫ (p.app U ⊗ₘ p.app V) =
      p.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ Lhg U V := by
  have hτ : schemeDerivedPullbackCompTensorNat₁ p = schemeDerivedPullbackCompTensorNat₂ p := by
    apply Localization.natTrans₂_ext Q Q W W
    intro K M
    change Functor.OplaxMonoidal.δ (Lg ⋙ Lh) (Q.obj K) (Q.obj M) ≫
        (p.app (Q.obj K) ⊗ₘ p.app (Q.obj M)) =
      p.app (Q.obj K ⊗ Q.obj M) ≫ Functor.OplaxMonoidal.δ Lhg (Q.obj K) (Q.obj M)
    rw [Functor.OplaxMonoidal.comp_δ, Category.assoc]
    exact h K M
  have e : Functor.OplaxMonoidal.δ (Lg ⋙ Lh) U V ≫ (p.app U ⊗ₘ p.app V) =
      p.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ Lhg U V :=
    congrArg (fun τ => (τ.app U).app V) hτ
  rw [Functor.OplaxMonoidal.comp_δ, Category.assoc] at e
  exact e

end HodgeAtoms
