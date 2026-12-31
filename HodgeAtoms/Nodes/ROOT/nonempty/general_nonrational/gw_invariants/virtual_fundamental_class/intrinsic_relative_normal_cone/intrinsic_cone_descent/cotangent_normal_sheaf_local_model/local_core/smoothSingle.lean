module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.singleHomologySquare

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack.CotangentLocal

universe u
set_option backward.isDefEq.respectTransparency false
/-- The degree-zero homology of the derived comparison on a single is given by
the comparison on cochains and the exact functor's homology isomorphism. -/
theorem smoothSingle_homology {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (D : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ D ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (M : A) :
    let K := (CochainComplex.singleFunctor A 0).obj M
    let H := DerivedCategory.homologyFunctor B 0
    H.map (derivedSingleCochainComparison F D α 0 M) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).hom.app (F.obj M) =
      H.map (α.app K) ≫ (DerivedCategory.homologyFunctorFactors B 0).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        ((K.sc 0).mapHomologyIso F).hom ≫ F.map (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom := by
  intro K H
  have hn := (DerivedCategory.homologyFunctorFactors B 0).hom.naturality
    ((singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M)
  simp only [CategoryTheory.Functor.comp_map] at hn
  rw [derivedSingleCochainComparison_eq_public, H.map_comp, Category.assoc,
    Stacks.TopSingleProjection.singleFunctorCompHomologyFunctorIso_hom_app]
  erw [reassoc_of% hn]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (single_mapHomology_square F 0 M).symm)

end HodgeAtoms.Stack.CotangentLocal
