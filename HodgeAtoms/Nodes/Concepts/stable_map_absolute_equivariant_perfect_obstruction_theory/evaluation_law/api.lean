module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law

/-!
# API for the evaluation law of a coinduced module
-/

public section

open CategoryTheory

namespace HodgeAtoms

theorem isCoinductionEvaluation_iff
    {C D E : Type*} [Category* C] [Category* D] [Category* E] {P A : C ⥤ D} {Q M B : D ⥤ E}
    (m : P ⋙ Q ≅ P ⋙ M) (w : A ⋙ Q ≅ P ⋙ B) (z : A ⋙ M ≅ A ⋙ B)
    {Y Z : C} (y : P.obj Y ≅ A.obj Y) (x : P.obj Z ≅ A.obj Z) (h : Y ⟶ Z) :
    IsCoinductionEvaluation m w z y x h ↔
      ∃ ev : P.obj Z ⟶ A.obj Y, P.map h ≫ ev = y.hom ∧
        m.hom.app Z ≫ M.map ev ≫ z.hom.app Y = Q.map x.hom ≫ w.hom.app Z ≫ B.map ev ∧
        ∀ f g : P.obj Y ⟶ A.obj Z, Q.map f ≫ w.hom.app Z ≫ B.map ev =
          Q.map g ≫ w.hom.app Z ≫ B.map ev → f = g :=
  Iff.rfl

end HodgeAtoms
