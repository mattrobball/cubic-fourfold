module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square

public section

open CategoryTheory

namespace HodgeAtoms

/-- In each degree, the transformation of complexes around a square is the transformation of the
terms. -/
theorem mapCochainSquare_app_f {A B B' E : Type*} [Category* A] [Category* B] [Category* B']
    [Category* E] [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive E]
    {F : A ⥤ B} {F' : B ⥤ E} {G : A ⥤ B'} {G' : B' ⥤ E} [F.Additive] [F'.Additive] [G.Additive]
    [G'.Additive] (σ : F ⋙ F' ⟶ G ⋙ G') (X : CochainComplex A ℤ) (i : ℤ) :
    ((mapCochainSquare σ).app X).f i = σ.app (X.X i) := by
  rfl

/-- The transformation of complexes around a square given by a composite of three transformations is
the composite of the transformations of complexes. -/
theorem mapCochainSquare_app_comp₃ {A B B' E : Type*} [Category* A] [Category* B] [Category* B']
    [Category* E] [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive E]
    {F : A ⥤ B} {F' : B ⥤ E} {G : A ⥤ B'} {G' : B' ⥤ E} [F.Additive] [F'.Additive] [G.Additive]
    [G'.Additive] {H H' : A ⥤ E} [H.Additive] [H'.Additive] (a : F ⋙ F' ⟶ H) (b : H ⟶ H')
    (c : H' ⟶ G ⋙ G') (X : CochainComplex A ℤ) :
    (mapCochainSquare (a ≫ b ≫ c)).app X =
      (NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app X ≫
        (NatTrans.mapHomologicalComplex b (ComplexShape.up ℤ)).app X ≫
          (NatTrans.mapHomologicalComplex c (ComplexShape.up ℤ)).app X := by
  exact HomologicalComplex.hom_ext _ _ fun _ => rfl

end HodgeAtoms
