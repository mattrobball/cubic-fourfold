module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.double_nat
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack
universe t t'

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a map from a double complex in two steps computes its
transport along the composite, under the derived comparison for the second step. -/
theorem doubleLowerComparison
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} B] [HasDerivedCategory.{t'} E]
    (F : A ⥤ B) [F.Additive]
    (W : B ⥤ E) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (d : Arrow A) {K : CochainComplex A ℤ} (i : (cochainDoubleFunctor A 0).obj d ⟶ K) :
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let I : W.mapArrow ⋙ D ≅ G ⋙ W.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso W 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor B 0)
        W.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    I.hom.app (F.mapArrow.obj d) ≫ W.mapDerivedCategory.map (DerivedCategory.Q.map
      ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i)) ≫
        W.mapDerivedCategoryFactors.hom.app (Fc.obj K) =
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso (F ⋙ W) 0).hom.app d ≫
        ((F ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)).map i) := by
  intro G D I Fc
  let j := (cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i
  let Wc := W.mapHomologicalComplex (ComplexShape.up ℤ)
  let b := F.mapArrow.obj d
  have he : I.hom.app b =
      DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W 0).hom.app b) ≫
        W.mapDerivedCategoryFactors.inv.app ((cochainDoubleFunctor B 0).obj b) := by
    simp [I, Functor.comp_obj]
    exact Category.id_comp _
  have hn := W.mapDerivedCategoryFactors.hom.naturality j
  simp only [Functor.comp_map] at hn
  rw [he, hn, cochainDoubleFunctorMapComplexIso_comp_hom_app]
  change (_ ≫ _) ≫ W.mapDerivedCategoryFactors.hom.app ((cochainDoubleFunctor B 0).obj b) ≫ DerivedCategory.Q.map (Wc.map j) =
    DerivedCategory.Q.map ((_ ≫ _) ≫ Wc.map (Fc.map i))
  rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Category.assoc]
  dsimp only [j]
  rw [Functor.map_comp Wc]

end HodgeAtoms.Stack
