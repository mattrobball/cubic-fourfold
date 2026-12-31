module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.functional_restrict

public section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A change of the test functor by a natural isomorphism acts on
sections by restriction. This is semilinear and preserves evaluation. -/
theorem markedTestSections {U : Scheme.{0}} {C : Type*} [Category* C]
    {P Q : C ⥤ Over U} (i : Q ≅ P) (N : QuasicoherentSheaf U) :
    ∃ a : ∀ V, Γ((pullback (P.obj V).hom).obj N.obj, ⊤) ≃+
        Γ((pullback (Q.obj V).hom).obj N.obj, ⊤),
      (∀ {V W} (f : W ⟶ V) s, a W (bigSectionsRestrict N.obj (P.map f) s) =
        bigSectionsRestrict N.obj (Q.map f) (a V s)) ∧
      (∀ V (r : Γ((P.obj V).left, ⊤)) s, a V (r • s) =
        (i.hom.app V).left.appTop.hom r • a V s) ∧
      (∀ V (x : P.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) s,
        (relativeSpecSymmetricAlgebraPullbackHomEquiv N (Q.obj V) (i.hom.app V ≫ x)).app ⊤ (a V s) =
          (i.hom.app V).left.appTop.hom
            ((relativeSpecSymmetricAlgebraPullbackHomEquiv N (P.obj V) x).app ⊤ s)) ∧
      ∀ V s, a V s = bigSectionsRestrict N.obj (i.hom.app V) s := by
  let a (V : C) : Γ((pullback (P.obj V).hom).obj N.obj, ⊤) ≃+
      Γ((pullback (Q.obj V).hom).obj N.obj, ⊤) :=
    { toFun := bigSectionsRestrict N.obj (i.hom.app V)
      invFun := bigSectionsRestrict N.obj (i.inv.app V)
      left_inv := fun s => by rw [← bigSectionsRestrict_comp, i.inv_hom_id_app, bigSectionsRestrict_id]
      right_inv := fun s => by rw [← bigSectionsRestrict_comp, i.hom_inv_id_app, bigSectionsRestrict_id]
      map_add' := map_add _ }
  refine ⟨a, ?_, fun V r s => map_smulₛₗ (bigSectionsRestrict N.obj (i.hom.app V)) r s,
    fun V x s => markedFunctionalRestrict N (i.hom.app V) x s, fun _ _ => rfl⟩
  intro V W f s
  exact (bigSectionsRestrict_comp N.obj (i.hom.app W) (P.map f) s).symm.trans
    ((congrArg (fun g => bigSectionsRestrict N.obj g s) (i.hom.naturality f).symm).trans
      (bigSectionsRestrict_comp N.obj (Q.map f) (i.hom.app V) s))

set_option backward.isDefEq.respectTransparency false in
/-- Corresponding points on naturally isomorphic test functors give
the same value after restricting a section on a further test. -/
theorem markedFunctionalPair {U : Scheme.{0}} {C : Type*} [Category* C]
    {P Q : C ⥤ Over U} (i : Q ≅ P) (N : QuasicoherentSheaf U)
    {V W : C} (f : W ⟶ V)
    (x : P.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
    (y : Q.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
    (h : i.hom.app V ≫ x = y)
    (s : Γ((pullback (P.obj W).hom).obj N.obj, ⊤)) :
    (relativeSpecSymmetricAlgebraPullbackHomEquiv N (Q.obj W) (Q.map f ≫ y)).app ⊤
        (bigSectionsRestrict N.obj (i.hom.app W) s) =
      (i.hom.app W).left.appTop.hom
        ((relativeSpecSymmetricAlgebraPullbackHomEquiv N (P.obj W) (P.map f ≫ x)).app ⊤ s) := by
  rw [← h, i.hom.naturality_assoc]
  exact markedFunctionalRestrict N _ _ _

end HodgeAtoms.Stack
