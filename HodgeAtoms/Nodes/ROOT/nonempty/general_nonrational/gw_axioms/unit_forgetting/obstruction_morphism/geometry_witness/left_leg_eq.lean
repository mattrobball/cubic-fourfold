module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.left_leg_cast_helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.reassoc_lift_eval
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise, the reassociated universe lift of `abs.whiskerLeft fst` agrees with the
reassociated whiskering of `liftStrongTrans fst` as strong transformations. -/
theorem liftStrongTrans_whiskerLeft_eq
    {S : Scheme.{0}}
    (abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {V Mabs : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (fst : V ⟶ Mabs) :
    liftStrongTrans.{1} (abs.whiskerLeft fst) ≫
        eqToHom (pseudofunctor_comp_assoc abs Mabs catULift.{1}) ≫
        abs.whiskerLeft (𝟙 (Mabs.comp catULift.{1})) =
      eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}) ≫
        abs.whiskerLeft (liftStrongTrans.{1} fst) := by
  have castNat {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      (h : F = G) (ζ : G ⟶ H) {a b : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (x : F.obj a) (y : G.obj a) (hxy : HEq x y) :
      HEq (((eqToHom h ≫ ζ).naturality f).hom.toNatTrans.app x)
        ((ζ.naturality f).hom.toNatTrans.app y) := by
    subst G
    cases eq_of_heq hxy
    apply heq_of_eq
    change ((𝟙 F ≫ ζ).naturality f).hom.toNatTrans.app x =
      (ζ.naturality f).hom.toNatTrans.app x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    exact (congrArg (· ≫ (ζ.naturality f).hom.toNatTrans.app x)
      ((ζ.app b).toFunctor.map_id ((F.map f).toFunctor.obj x))).trans (Category.id_comp _)
  have catEq {A B : Cat.{1, 1}} {s t u v : A ⟶ B}
      (hs : s = t) (hu : u = v) (α : s ≅ u) (β : t ≅ v)
      (h : ∀ x, HEq (α.hom.toNatTrans.app x) (β.hom.toNatTrans.app x)) :
      HEq α β := by
    subst t v
    apply heq_of_eq
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (h x)
  apply HodgeAtoms.strongTrans_ext_heq (liftStrongTrans_whiskerLeft_app_eq abs fst)
  intro a b f
  refine catEq (congrArg (_ ≫ ·) (liftStrongTrans_whiskerLeft_app_eq abs fst b))
    (congrArg (· ≫ _) (liftStrongTrans_whiskerLeft_app_eq abs fst a)) _ _ ?_
  intro x
  have L := liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_hom_app_heq
    abs (abs.whiskerLeft fst) (pseudofunctor_comp_assoc abs Mabs catULift.{1})
      (𝟙 (Mabs.comp catULift.{1})) f x
  have R := castNat (pseudofunctor_comp_assoc abs V catULift.{1})
    (abs.whiskerLeft (liftStrongTrans.{1} fst)) f x x HEq.rfl
  refine L.trans (HEq.trans (heq_of_eq ?_) R.symm)
  rw [Pseudofunctor.StrongTrans.id_naturality_hom_app]
  refine (Category.comp_id _).trans ?_
  apply ULift.ext
  exact (liftStrongTrans_naturality_hom_down fst (abs.map f)
    (ULiftHom.objDown.{1, 1} x)).symm

end HodgeAtoms.Stack
