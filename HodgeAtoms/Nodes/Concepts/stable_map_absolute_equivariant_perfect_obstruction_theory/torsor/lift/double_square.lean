module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.double_nat

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A square of termwise pullbacks of two-term complexes commutes when it commutes on each of the two
terms. -/
theorem cochainDoubleMap_hexagon {Z X P G R : Type*}
    [Category* Z] [HasZeroMorphisms Z] [HasZeroObject Z]
    [Category* X] [HasZeroMorphisms X] [HasZeroObject X]
    [Category* P] [HasZeroMorphisms P] [HasZeroObject P]
    [Category* G] [HasZeroMorphisms G] [HasZeroObject G]
    [Category* R] [HasZeroMorphisms R] [HasZeroObject R]
    (q : Z ⥤ P) (p : X ⥤ P) (a b : P ⥤ R) (s m : X ⥤ G) (t : G ⥤ R)
    [q.PreservesZeroMorphisms] [p.PreservesZeroMorphisms] [a.PreservesZeroMorphisms]
    [b.PreservesZeroMorphisms] [s.PreservesZeroMorphisms] [m.PreservesZeroMorphisms]
    [t.PreservesZeroMorphisms]
    (θ : q ⋙ a ≅ q ⋙ b) (ca : p ⋙ a ≅ s ⋙ t) (cb : p ⋙ b ≅ m ⋙ t) (n : ℤ)
    {d : Arrow Z} {D : Arrow X} (e : q.mapArrow.obj d ≅ p.mapArrow.obj D)
    (l : s.mapArrow.obj D ≅ m.mapArrow.obj D)
    (hl : a.map e.hom.left ≫ ca.hom.app D.left ≫ t.map l.hom.left =
      θ.hom.app d.left ≫ b.map e.hom.left ≫ cb.hom.app D.left)
    (hr : a.map e.hom.right ≫ ca.hom.app D.right ≫ t.map l.hom.right =
      θ.hom.app d.right ≫ b.map e.hom.right ≫ cb.hom.app D.right) :
    (a.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso q n).inv.app d ≫ (cochainDoubleFunctor P n).map e.hom ≫
          (cochainDoubleFunctorMapComplexIso p n).hom.app D) ≫
      (NatIso.mapHomologicalComplex ca (ComplexShape.up ℤ)).hom.app
        ((cochainDoubleFunctor X n).obj D) ≫
      (t.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso s n).inv.app D ≫ (cochainDoubleFunctor G n).map l.hom ≫
          (cochainDoubleFunctorMapComplexIso m n).hom.app D) =
    (NatIso.mapHomologicalComplex θ (ComplexShape.up ℤ)).hom.app ((cochainDoubleFunctor Z n).obj d) ≫
      (b.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cochainDoubleFunctorMapComplexIso q n).inv.app d ≫ (cochainDoubleFunctor P n).map e.hom ≫
          (cochainDoubleFunctorMapComplexIso p n).hom.app D) ≫
      (NatIso.mapHomologicalComplex cb (ComplexShape.up ℤ)).hom.app
        ((cochainDoubleFunctor X n).obj D) := by
  rw [mapHomologicalComplex_cochainDouble_mapIso_expand' a q p n e,
    mapHomologicalComplex_cochainDouble_mapIso_expand' b q p n e,
    mapHomologicalComplex_cochainDouble_mapIso_expand' t s m n l,
    natIso_mapHomologicalComplex_cochainDouble_expand _ _ ca n D,
    natIso_mapHomologicalComplex_cochainDouble_expand _ _ cb n D,
    natIso_mapHomologicalComplex_cochainDouble_expand _ _ θ n d]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp_assoc]
  refine congrArg (· ≫ _) (congrArg _ ?_)
  apply Arrow.hom_ext
  · simpa using hl
  · simpa using hr

end HodgeAtoms
