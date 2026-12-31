module
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
public section
open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory HomologicalComplex

namespace HodgeAtoms

/-- If the first extension group from the zero term vanishes, every derived
map from the double to a single in degree minus one has a cochain representative. -/
theorem coneSpecialization_doubleLift {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B M : C} (d : A ⟶ B)
    (h : ∀ f : Q.obj ((CochainComplex.singleFunctor C 0).obj B) ⟶
      Q.obj ((CochainComplex.singleFunctor C (-1)).obj M), f = 0)
    (a : Q.obj (double d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) ⟶
      Q.obj ((CochainComplex.singleFunctor C (-1)).obj M)) :
    ∃ v : double d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) ⟶
      (CochainComplex.singleFunctor C (-1)).obj M, Q.map v = a := by
  let e := Stacks.CochainComplex.doubleIsoMappingCone d
    (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
  let f := (CochainComplex.singleFunctor C 0).map d
  let t := (CochainComplex.mappingCone.triangle f).mor₃
  let s := ((CochainComplex.singleFunctors C).shiftIso 1 (-1) 0 (by decide)).app A
  let i := (Q.commShiftIso (1 : ℤ)).app ((CochainComplex.singleFunctor C 0).obj A)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (mappingCone_triangle_distinguished f)
    (Q.map e.inv ≫ a) (h _)
  change Q.map e.inv ≫ a = (Q.map t ≫ i.hom) ≫ g at hg
  obtain ⟨b, hb⟩ := (DerivedCategory.singleFunctor C (-1)).map_surjective
    (show (DerivedCategory.singleFunctor C (-1)).obj A ⟶
      (DerivedCategory.singleFunctor C (-1)).obj M from Q.map s.inv ≫ i.hom ≫ g)
  change Q.map ((CochainComplex.singleFunctor C (-1)).map b) = _ at hb
  refine ⟨e.hom ≫ t ≫ s.hom ≫ (CochainComplex.singleFunctor C (-1)).map b, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hb, ← Category.assoc (Q.map s.hom),
    ← Functor.map_comp, s.hom_inv_id, Q.map_id, Category.id_comp,
    ← Category.assoc (Q.map t), ← hg, ← Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    Q.map_id, Category.id_comp]

end HodgeAtoms
