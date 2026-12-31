module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public section

open CategoryTheory

namespace HodgeAtoms

/-- A square to a sheaf in degree zero induces the ordinary linearization
square after taking cohomology and identifying the target. -/
theorem homology_single_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F G : C ⥤ D) (P A : DerivedCategory C ⥤ DerivedCategory D)
    (K : DerivedCategory C) (M : C) (f : K ⟶ (DerivedCategory.singleFunctor C 0).obj M)
    (α : P.obj K ⟶ A.obj K) (β : F.obj M ⟶ G.obj M) :
    let H := DerivedCategory.homologyFunctor C 0
    let J := DerivedCategory.homologyFunctor D 0
    let L := DerivedCategory.singleFunctor C 0
    let R := DerivedCategory.singleFunctor D 0
    let s := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
    let t := DerivedCategory.singleFunctorCompHomologyFunctorIso D 0
    ∀ (ep : H ⋙ F ≅ P ⋙ J) (ea : H ⋙ G ≅ A ⋙ J)
      (l : F.obj (H.obj K) ⟶ G.obj (H.obj K))
      (p : P.obj (L.obj M) ⟶ R.obj (F.obj M)) (a : A.obj (L.obj M) ⟶ R.obj (G.obj M)),
      l ≫ ea.hom.app K = ep.hom.app K ≫ J.map α →
      ep.hom.app (L.obj M) ≫ J.map p ≫ t.hom.app (F.obj M) = F.map (s.hom.app M) →
      ea.hom.app (L.obj M) ≫ J.map a ≫ t.hom.app (G.obj M) = G.map (s.hom.app M) →
      P.map f ≫ p ≫ R.map β = α ≫ A.map f ≫ a →
      F.map (H.map f ≫ s.hom.app M) ≫ β = l ≫ G.map (H.map f ≫ s.hom.app M) := by
  intro H J L R s t ep ea l p a hl hp ha hs
  have hF : F.map (H.map f) ≫ ep.hom.app (L.obj M) = ep.hom.app K ≫ J.map (P.map f) :=
    ep.hom.naturality f
  have hG : G.map (H.map f) ≫ ea.hom.app (L.obj M) = ea.hom.app K ≫ J.map (A.map f) :=
    ea.hom.naturality f
  have hb : J.map (R.map β) ≫ t.hom.app (G.obj M) = t.hom.app (F.obj M) ≫ β :=
    t.hom.naturality β
  have h : J.map (P.map f) ≫ J.map p ≫ J.map (R.map β) =
      J.map α ≫ J.map (A.map f) ≫ J.map a := by
    simpa only [Functor.map_comp] using congrArg J.map hs
  rw [F.map_comp, G.map_comp, ← hp, ← ha, Category.assoc, Category.assoc, Category.assoc,
    ← hb, ← Category.assoc (F.map (H.map f)), hF, Category.assoc,
    ← Category.assoc (G.map (H.map f)), hG, Category.assoc, ← Category.assoc l, hl,
    Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun z => ep.hom.app K ≫ z ≫ t.hom.app (G.obj M)) h

end HodgeAtoms
