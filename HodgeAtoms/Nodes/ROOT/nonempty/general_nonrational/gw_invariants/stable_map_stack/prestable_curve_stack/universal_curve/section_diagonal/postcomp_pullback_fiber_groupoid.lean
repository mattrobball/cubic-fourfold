module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Groupoid

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe uF uG uH uT vF vG vH vT

/-- If the pullback over a composite is a thin groupoid, then the pullback before
postcomposition is a thin groupoid as well. -/
@[blueprint "postcomp_pullback_fiber_groupoid"]
theorem postcomp_pullback_fiber_groupoid
    {F : Type uF} {G : Type uG} {H : Type uH} {T : Type uT}
    [Category.{vF} F] [Category.{vG} G] [Category.{vH} H] [Category.{vT} T]
    (f : F ⥤ G) (g : G ⥤ H) (t : T ⥤ G)
    (hgrp : IsGroupoid (CategoricalPullback (f ⋙ g) (t ⋙ g)))
    (hthin : Quiver.IsThin (CategoricalPullback (f ⋙ g) (t ⋙ g))) :
    IsGroupoid (CategoricalPullback f t) ∧
      Quiver.IsThin (CategoricalPullback f t) := by
  letI : IsGroupoid (CategoricalPullback (f ⋙ g) (t ⋙ g)) := hgrp
  let S :
      CategoricalPullback.CatCommSqOver (f ⋙ g) (t ⋙ g) (CategoricalPullback f t) :=
    { fst := CategoricalPullback.π₁ f t
      snd := CategoricalPullback.π₂ f t
      iso :=
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (CategoricalPullback.catCommSq f t).iso g ≪≫
          Functor.associator _ _ _ }
  let Q := CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (f ⋙ g) (t ⋙ g) (CategoricalPullback f t) |>.obj S
  have Q_map_fst {x y : CategoricalPullback f t} (a : x ⟶ y) :
      (Q.map a).fst = a.fst := rfl
  have Q_map_snd {x y : CategoricalPullback f t} (a : x ⟶ y) :
      (Q.map a).snd = a.snd := rfl
  have hIso {x y : CategoricalPullback f t} (a : x ⟶ y) : IsIso a := by
    have hmap : IsIso (Q.map a) := by infer_instance
    have hparts :=
      (CategoricalPullback.isIso_iff (f ⋙ g) (t ⋙ g) (Q.map a)).mp hmap
    have hfst : IsIso a.fst := by
      rw [← Q_map_fst a]
      exact hparts.1
    have hsnd : IsIso a.snd := by
      rw [← Q_map_snd a]
      exact hparts.2
    letI : IsIso a.fst := hfst
    letI : IsIso a.snd := hsnd
    let e := CategoricalPullback.mkIso (asIso a.fst) (asIso a.snd) a.w
    have he : e.hom = a := by
      apply CategoricalPullback.hom_ext <;> rfl
    rw [← he]
    infer_instance
  refine ⟨⟨fun {x y} a => hIso a⟩, ?_⟩
  intro x y
  letI : Subsingleton (Q.obj x ⟶ Q.obj y) := hthin (Q.obj x) (Q.obj y)
  refine ⟨fun a b => ?_⟩
  have hab : Q.map a = Q.map b := Subsingleton.elim _ _
  apply CategoricalPullback.hom_ext
  · have h := congrArg (fun m => m.fst) hab
    dsimp only [Q, S,
      CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
      CategoricalPullback.π₁, CategoricalPullback.π₂] at h
    exact h
  · have h := congrArg (fun m => m.snd) hab
    dsimp only [Q, S,
      CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
      CategoricalPullback.π₁, CategoricalPullback.π₂] at h
    exact h

end HodgeAtoms.Stack
