module
public import Mathlib.Algebra.Homology.Additive
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Identity comparisons for a functor on both sides act on cochain complexes
by the same comparisons degree by degree. -/
theorem coneSpecialization_complexUnit {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D]
    {I : C ⥤ C} {J : D ⥤ D} (G : C ⥤ D) [I.Additive] [J.Additive] [G.Additive]
    (e : I ≅ 𝟭 C) (f : J ≅ 𝟭 D) (a : G ≅ I ⋙ G) (b : G ≅ G ⋙ J)
    (h : (∀ M, a.hom.app M = G.map (e.inv.app M)) ∧
      (∀ M, b.hom.app M = f.inv.app (G.obj M))) (L : CochainComplex C ℤ) :
    let F := G.mapHomologicalComplex (ComplexShape.up ℤ)
    let l := (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let m := (NatIso.mapHomologicalComplex f (ComplexShape.up ℤ)).trans
      (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
    let rL := Functor.mapHomologicalComplexCompIso a.symm (ComplexShape.up ℤ)
    let rR := Functor.mapHomologicalComplexCompIso b.symm (ComplexShape.up ℤ)
    F.map (l.inv.app L) = rL.inv.app L ∧ m.inv.app (F.obj L) = rR.inv.app L := by
  constructor
  · apply HomologicalComplex.hom_ext
    intro n
    exact (congrArg G.map (Category.id_comp (e.inv.app (L.X n)))).trans (h.1 (L.X n)).symm
  · apply HomologicalComplex.hom_ext
    intro n
    exact (Category.id_comp (f.inv.app (G.obj (L.X n)))).trans (h.2 (L.X n)).symm

end HodgeAtoms.Stack
