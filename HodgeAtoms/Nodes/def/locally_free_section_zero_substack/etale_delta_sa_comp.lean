module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- For a big-site arrow `u` into the test object of a scheme point `j'`, the arrow `δsa`
built from `u` by inverting the element arrow at `j'` composes with that element arrow to
give `u` back. -/
@[blueprint "etale_delta_sa_comp"]
theorem etaleDeltaSa_comp {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    {j' : U.V.obj.Elements} {d : Y.toSchPseudofunctor.CoGrothendieck}
    (u : d ⟶ etaleElemToCoGroth U j')
    (hinst : IsIso (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).fiber) :
    (⟨𝟙 d.base, u.fiber ≫
        @CategoryTheory.inv _ _ _ _ (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).fiber hinst ≫
          (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app _⟩ :
      d ⟶ etaleElemToCoGroth U
        (Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))) ≫
      etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2)) = u := by
  have he_base : (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).base = u.base := by
    simp only [etaleElemHomToCoGroth, Pseudofunctor.CoGrothendieck.map_map_base]
    exact Quiver.Hom.unop_op u.base
  have hobj : (Y.toSchPseudofunctor.map u.base.op.toLoc).toFunctor.obj
        (etaleElemToCoGroth U j').fiber =
      (Y.toSchPseudofunctor.map ((etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).base.op.toLoc ≫ (𝟙 d.base).op.toLoc)).toFunctor.obj
        (etaleElemToCoGroth U j').fiber :=
    congrArg (fun t => (Y.toSchPseudofunctor.map t).toFunctor.obj
      (etaleElemToCoGroth U j').fiber)
      (by
        rw [he_base, ← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp]
        erw [Category.id_comp])
  ext
  · simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, he_base]
  · have hcancel : ∀ {Z : ↑(Y.toSchPseudofunctor.obj ⟨op d.base⟩)}
        (h : ((Y.toSchPseudofunctor.map
          (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).base.op.toLoc).toFunctor.obj
            (etaleElemToCoGroth U j').fiber) ⟶ Z),
        (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app
            ((Y.toSchPseudofunctor.map
              (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).base.op.toLoc).toFunctor.obj
                (etaleElemToCoGroth U j').fiber) ≫
          (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).hom.toNatTrans.app
            ((Y.toSchPseudofunctor.map
              (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).base.op.toLoc).toFunctor.obj
                (etaleElemToCoGroth U j').fiber) ≫ h =
        𝟙 _ ≫ h := by
      intro Z h
      simp [← Cat.Hom₂.comp_app]
    have key : (u.fiber ≫
        @CategoryTheory.inv _ _ _ _ (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).fiber hinst ≫
        (Y.toSchPseudofunctor.mapId ⟨op d.base⟩).inv.toNatTrans.app
          (etaleElemToCoGroth U
            (Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).fiber) ≫
        (Y.toSchPseudofunctor.map
          (𝟙 (LocallyDiscrete.mk (op d.base)))).toFunctor.map
          (etaleElemHomToCoGroth U (⟨u.base.op, rfl⟩ : j' ⟶ Functor.elementsMk U.V.obj (op d.base) (U.V.obj.map u.base.op j'.2))).fiber ≫
        (Y.toSchPseudofunctor.mapComp
          u.base.op.toLoc
          (𝟙 (LocallyDiscrete.mk (op d.base)))).inv.toNatTrans.app
          (etaleElemToCoGroth U j').fiber =
      u.fiber ≫ eqToHom hobj := by
      simp [he_base,
        ← NatTrans.naturality_assoc,
        ← Cat.Hom₂.comp_app]
      erw [CategoryTheory.Pseudofunctor.mapComp_id_right_inv_app]
      erw [hcancel]
      simp [he_base,
        Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂_eqToHom,
        PrelaxFunctor.map₂_id,
        ← Cat.Hom₂.comp_app]
      erw [PrelaxFunctor.map₂_id]
      simp
    exact key

end HodgeAtoms.Stack
