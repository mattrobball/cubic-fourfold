module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

/-- A square on complexes concentrated in one degree is the single
complex of the original square in the standard identifications. -/
theorem markedCochainSingleSquare {A B B' E : Type*} [Category* A] [Category* B] [Category* B']
    [Category* E] [Abelian A] [Abelian B] [Abelian B'] [Abelian E]
    {F : A ⥤ B} {F' : B ⥤ E} {G : A ⥤ B'} {G' : B' ⥤ E} [F.Additive] [F'.Additive] [G.Additive]
    [G'.Additive] (σ : F ⋙ F' ⟶ G ⋙ G') (n : ℤ) (M : A) :
    let c := ComplexShape.up ℤ
    let X := (single A c n).obj M
    (mapCochainSquare σ).app X ≫
      (G'.mapHomologicalComplex c).map ((singleMapHomologicalComplex G c n).hom.app M) ≫
        (singleMapHomologicalComplex G' c n).hom.app (G.obj M) =
    (F'.mapHomologicalComplex c).map ((singleMapHomologicalComplex F c n).hom.app M) ≫
      (singleMapHomologicalComplex F' c n).hom.app (F.obj M) ≫
        (single E c n).map (σ.app M) := by
  intro c X
  apply HomologicalComplex.to_single_hom_ext
  simp only [comp_f, mapCochainSquare_app_f, CategoryTheory.Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_hom_app_self, single_map_f_self, CategoryTheory.Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← G'.map_comp_assoc (singleObjXSelf c n (G.obj M)).inv, Iso.inv_hom_id,
    G'.map_id, Category.id_comp, ← F'.map_comp_assoc (singleObjXSelf c n (F.obj M)).inv,
    Iso.inv_hom_id, F'.map_id, Category.id_comp]
  exact (σ.naturality_assoc (singleObjXSelf c n M).hom _).symm

end HodgeAtoms.Stack
