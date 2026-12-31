module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- Paste two comparison squares and the relabelling square in the base to identify
the transported point with the comparison of the relabelled point. -/
theorem relabelComparedPullbackPoint
    {M C B : Type*} [Category* M] [Category* C] [Category* B]
    {P : M ⥤ B} {Q : C ⥤ B} (T : B ⥤ B)
    (x z y : CategoricalPullback P Q)
    {a b a' b' : B}
    (u : P.obj x.fst ≅ a) (v : Q.obj x.snd ≅ b) (m : a ≅ b)
    (u' : P.obj y.fst ≅ a') (v' : Q.obj y.snd ≅ b') (m' : a' ≅ b')
    (hx : x.iso.hom ≫ v.hom = u.hom ≫ m.hom)
    (hy : y.iso.hom ≫ v'.hom = u'.hom ≫ m'.hom)
    (e : P.obj z.fst ≅ T.obj (P.obj x.fst)) (d : Q.obj z.snd ≅ T.obj (Q.obj x.snd))
    (hz : z.iso.hom ≫ d.hom = e.hom ≫ T.map x.iso.hom)
    (i : T.obj a ≅ a') (j : T.obj b ≅ b')
    (hm : i.hom ≫ m'.hom = T.map m.hom ≫ j.hom)
    (l : z.fst ≅ y.fst) (r : z.snd ≅ y.snd)
    (hl : P.map l.hom ≫ u'.hom = e.hom ≫ T.map u.hom ≫ i.hom)
    (hr : Q.map r.hom ≫ v'.hom = d.hom ≫ T.map v.hom ≫ j.hom) :
    Nonempty (z ≅ y) := by
  refine ⟨CategoricalPullback.mkIso l r ?_⟩
  apply (cancel_mono v'.hom).mp
  have h := congrArg T.map hx
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [Category.assoc, hy, ← Category.assoc, hl, Category.assoc, Category.assoc, hm,
    Category.assoc z.iso.hom, hr, ← Category.assoc z.iso.hom, hz]
  rw [← Category.assoc (T.map u.hom), ← h, Category.assoc e.hom, Category.assoc (T.map x.iso.hom)]

end HodgeAtoms.Stack
