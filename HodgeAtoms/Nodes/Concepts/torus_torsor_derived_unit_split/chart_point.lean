module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Pasting
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback

namespace HodgeAtoms.Stack

/-- On each test scheme the Cartesian comparison cell recovers the chart point
uniquely from the isomorphism between the two objects over the base. -/
theorem existsUnique_chart_point_of_lift
    {P Z S B U W : Type*} [Category* P] [Category* Z] [Category* S]
    [Category* B] [Category* U] [Category* W] [IsDiscrete W] [IsDiscrete S] [IsDiscrete U]
    (z : Z ⥤ B) (e : S ⥤ B) (q : P ⥤ Z) (u : U ⥤ Z)
    (L : P ⥤ CategoricalPullback z e) [L.IsEquivalence]
    (θ : q ≅ L ⋙ π₁ z e)
    (R : W ⥤ CategoricalPullback q u) [R.IsEquivalence]
    (t : S) (v : U) (i : e.obj t ≅ z.obj (u.obj v)) :
    ∃! w : W,
      (⟨(L.obj (R.obj w).fst).snd, (R.obj w).snd,
        (z.mapIso ((R.obj w).iso.symm ≪≫ θ.app (R.obj w).fst) ≪≫
          (L.obj (R.obj w).fst).iso).symm⟩ :
        CategoricalPullback e (u ⋙ z)) = ⟨t, v, i⟩ := by
  let F := R ⋙ CategoricalPullback.swap q u ⋙ mapRight u L θ ⋙
    (pullbackRightPullbackFstEquiv z e u).functor ⋙ CategoricalPullback.swap (u ⋙ z) e
  have hF (w : W) : F.obj w =
      (⟨(L.obj (R.obj w).fst).snd, (R.obj w).snd,
        (z.mapIso ((R.obj w).iso.symm ≪≫ θ.app (R.obj w).fst) ≪≫
          (L.obj (R.obj w).fst).iso).symm⟩ : CategoricalPullback e (u ⋙ z)) := by
    simp only [F, Functor.comp_obj, CategoricalPullback.swap_obj, mapRight_obj]
    rfl
  let y : CategoricalPullback e (u ⋙ z) := ⟨t, v, i⟩
  refine ⟨F.objPreimage y, (hF _).symm.trans (IsDiscrete.eq_of_hom
    (F.objObjPreimageIso y).hom), ?_⟩
  intro w hw
  have h : F.obj w = y := (hF w).trans hw
  exact IsDiscrete.eq_of_hom (F.preimage (eqToHom h ≫ (F.objObjPreimageIso y).inv))

end HodgeAtoms.Stack
