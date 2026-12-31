module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseTowerSheafification

public section
open CategoryTheory Stacks.CategoryTheory.Sheaf AlgebraicTopology
open scoped CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Present the source of the first arrow of the tower by termwise scalar extension. -/
theorem affineObstruction_tower_source
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {A B D : Sheaf J CommRingCat.{w}} (g : A ⟶ B) (h : B ⟶ D) :
    ∃ i : ((towerExtendScalars.{w,w,w} J h).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cotangentComplex.{w,w,w} J g) ≅
        baseChangedCotangentComplex.{w,w,w} J g h,
      ∀ (j : ℤ), i.hom.f j ≫ (towerCotangentBaseChange.{w,w,w} J g h).f j =
        ((towerExtendRestrictAdjunction.{w,w,w} J h).homEquiv _ _).symm
          ((squareCotangentComplexMap (towerBaseChangeSquare.{w,w,w} J g h)).f j) := by
  refine ⟨(Stacks.HomologicalComplex.mapHomologicalComplexExtendIso (towerExtendScalars.{w,w,w} J h)
      ((alternatingFaceMapComplex _).obj (cotangentSimplicialModule.{w,w,w} J g).object)
      (ComplexShape.embeddingUpIntLE 0)).symm ≪≫
    ((ComplexShape.embeddingUpIntLE (0 : ℤ)).extendFunctor _).mapIso
      ((alternatingFaceMapComplexCompMapHomologicalComplexIso
        (towerExtendScalars.{w,w,w} J h)).app (cotangentSimplicialModule.{w,w,w} J g).object), ?_⟩
  intro j
  rw [Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc]
  exact towerCotangentBaseChange_f_eq_homEquiv_symm.{w,w,w} J g h j

end HodgeAtoms.Stack
