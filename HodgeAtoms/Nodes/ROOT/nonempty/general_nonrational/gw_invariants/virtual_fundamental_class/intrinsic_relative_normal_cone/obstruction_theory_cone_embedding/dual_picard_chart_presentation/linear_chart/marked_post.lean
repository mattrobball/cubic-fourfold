module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Postcompose a marked comparison on a chart with a fibrewise equivalence,
then pass to the larger base through a second marked comparison. -/
theorem chartMarkedPostcompose {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (θ : C ⥤ D) (p : C ⥤ E)
    (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) (Z : LocallyDiscrete Eᵒᵖ ⥤ᵖ Cat)
    {A B : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat} (H : A ⟶ B)
    (he : ∀ d, (H.app ⟨op d⟩).toFunctor.IsEquivalence)
    (t : C) (x : Q.obj ⟨op t⟩) (y : A.obj ⟨op (θ.obj t)⟩)
    (z : Z.obj ⟨op (p.obj t)⟩) :
    let M := θ.op.toPseudofunctor.comp A
    let N := θ.op.toPseudofunctor.comp B
    let X : Q.CoGrothendieck := ⟨t, x⟩
    let Y : M.CoGrothendieck := ⟨t, y⟩
    let Y' : N.CoGrothendieck := ⟨t, (H.app ⟨op (θ.obj t)⟩).toFunctor.obj y⟩
    let Z' : Z.CoGrothendieck := ⟨p.obj t, z⟩
    ∀ (g : Q.CoGrothendieck ≌ M.CoGrothendieck)
      (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget M ≅ Pseudofunctor.CoGrothendieck.forget Q)
      (i : g.functor.obj X ≅ Y), i.hom.base = v.hom.app X →
    ∀ (k : N.CoGrothendieck ≌ Z.CoGrothendieck)
      (w : k.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅
        Pseudofunctor.CoGrothendieck.forget N ⋙ p)
      (j : k.functor.obj Y' ≅ Z'), j.hom.base = w.hom.app Y' →
    ∃ (l : Q.CoGrothendieck ≌ Z.CoGrothendieck)
      (u : l.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅
        Pseudofunctor.CoGrothendieck.forget Q ⋙ p)
      (r : l.functor.obj X ≅ Z'), r.hom.base = u.hom.app X := by
  intro M N X Y Y' Z' g v i hi k w j hj
  let f := Pseudofunctor.CoGrothendieck.map (θ.op.toPseudofunctor.whiskerLeft H)
  have : f.IsEquivalence := coGrothendieckMap_isEquivalence _ (fun a => by
    rw [Pseudofunctor.whiskerLeft_app]
    exact he (θ.obj a.as.unop))
  refine ⟨(g.trans f.asEquivalence).trans k,
    Functor.isoWhiskerLeft (g.functor ⋙ f) w ≪≫ Functor.isoWhiskerRight v p,
    k.functor.mapIso (f.mapIso i) ≪≫ j, ?_⟩
  change (k.functor.map (f.map i.hom)).base ≫ j.hom.base =
    w.hom.app (f.obj (g.functor.obj X)) ≫ p.map (v.hom.app X)
  rw [hj, ← hi]
  exact w.hom.naturality (f.map i.hom)
end HodgeAtoms.Stack
