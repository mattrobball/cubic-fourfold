module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.joint_action
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.joint_biprod
public section
open CategoryTheory Limits
namespace HodgeAtoms
/-- Use the inverse direction so cancellation is only needed along the projection. -/
theorem actionPairInverseCocycle
    {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive E]
    {P A : C ⥤ D} {Q M B : D ⥤ E}
    (m : P ⋙ Q ≅ P ⋙ M) (w : A ⋙ Q ≅ P ⋙ B) (z : A ⋙ M ≅ A ⋙ B)
    [(P ⋙ Q).Additive] [(P ⋙ Q).PreservesMonomorphisms]
    {X Y Z : C} [HasBinaryBiproduct Y Z]
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y) (u : P.obj Z ≅ A.obj Z)
    (f : X ⟶ Y) (g : X ⟶ Z) (hm : Mono (biprod.lift f g))
    (hf : P.map f ≫ y.hom = x.hom ≫ A.map f) (hg : P.map g ≫ u.hom = x.hom ≫ A.map g)
    (hy : M.map y.inv ≫ m.inv.app Y = z.hom.app Y ≫ B.map y.inv ≫ w.inv.app Y ≫ Q.map y.inv)
    (hu : M.map u.inv ≫ m.inv.app Z = z.hom.app Z ≫ B.map u.inv ≫ w.inv.app Z ≫ Q.map u.inv) :
    M.map x.inv ≫ m.inv.app X = z.hom.app X ≫ B.map x.inv ≫ w.inv.app X ≫ Q.map x.inv := by
  refine actionCocycle_of_jointlyMonic z.symm w.symm m.symm x.inv y.inv u.inv f g ?_ ?_ hy hu ?_
  · rw [Iso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact jointCancelMappedBiprod (P ⋙ Q) f g (inferInstance)

end HodgeAtoms
