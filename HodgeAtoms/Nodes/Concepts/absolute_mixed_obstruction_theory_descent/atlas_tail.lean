module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.overlap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
/-- Evaluate a whiskered action cell followed by a change of projection. -/
theorem mixedAtlasTail {K Y M Q : SchPseudofunctor.{0}} (t : K ⟶ Y) (s r : Y ⟶ M) (A : M ⟶ Q)
    (c : s ≫ A ≅ r ≫ A) (p : K ⟶ M) (e : t ≫ r = p) V (x : K.obj V) :
    cellAt ((α_ t s A) ≪≫ Bicategory.whiskerLeftIso t c ≪≫
      (α_ t r A).symm ≪≫ eqToIso (congrArg (· ≫ A) e)).hom V x =
      cellAt c.hom V ((t.app V).toFunctor.obj x) ≫
        (A.app V).toFunctor.map (eqToHom (congrArg (fun f => (f.app V).toFunctor.obj x) e)) := by
  subst p
  change 𝟙 _ ≫ cellAt c.hom V ((t.app V).toFunctor.obj x) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm

end HodgeAtoms
