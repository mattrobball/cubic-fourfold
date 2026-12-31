module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.slice_equality
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Extend a triangle over the new slice followed by a strictly commuting
inclusion square, keeping track of the middle comparison. -/
theorem sliceExtensionMap_naturalityIso {W : Scheme.{0}}
    {AP AQ D : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{0,1}} (qW : AP ⟶ AQ)
    (a : AP ⟶ D) (q : D ⟶ AQ) (γ : a ≫ q ≅ qW)
    {R S : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}} (s : R ⟶ S) :
    let A := (Over.forget W).op.toPseudofunctor
    let t := sliceExtensionMap qW
    ∀ (i : AP ⟶ A.comp (sliceExtension AP)) (j : AQ ⟶ A.comp (sliceExtension AQ))
      (k : D ⟶ A.comp R) (l : AQ ⟶ A.comp S)
      (hi : IsSliceInclusion.{1,0,0,1} AP i) (hj : IsSliceInclusion.{1,0,0,1} AQ j)
      (f : sliceExtension AP ⟶ R) (g : sliceExtension AQ ⟶ S)
      (α : i ≫ A.whiskerLeft f ≅ a ≫ k) (β : j ≫ A.whiskerLeft g ≅ l)
      (hD : k ≫ A.whiskerLeft s = q ≫ l),
      ∃ (e : f ≫ s ≅ t ≫ g),
        ∀ (T : Scheme.{0}) (u : T ⟶ W)
        (x : AP.obj ⟨op (Over.mk u)⟩),
        let U := (show LocallyDiscrete (Over W)ᵒᵖ from ⟨op (Over.mk u)⟩)
        (e.hom.as.app ⟨op T⟩).toNatTrans.app ((i.app U).toFunctor.obj x) =
          (s.app ⟨op T⟩).toFunctor.map ((α.hom.as.app U).toNatTrans.app x) ≫
          eqToHom (congrArg (fun z : D ⟶ A.comp S => (z.app U).toFunctor.obj
            ((a.app U).toFunctor.obj x)) hD) ≫
          (l.app U).toFunctor.map ((γ.hom.as.app U).toNatTrans.app x) ≫
          (β.inv.as.app U).toNatTrans.app ((qW.app U).toFunctor.obj x) ≫
          (g.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg
            (fun z : AP ⟶ A.comp (sliceExtension AQ) => (z.app U).toFunctor.obj x)
            (sliceExtensionMap_comp_inclusion hi hj qW)).symm) := by
  intro A t i j k l hi hj f g α β hD
  let η : i ≫ A.whiskerLeft (f ≫ s) ≅ i ≫ A.whiskerLeft (t ≫ g) :=
    (α_ i (A.whiskerLeft f) (A.whiskerLeft s)).symm ≪≫
      whiskerRightIso α (A.whiskerLeft s) ≪≫
      (α_ a k (A.whiskerLeft s)) ≪≫ whiskerLeftIso a (eqToIso hD) ≪≫
      (α_ a q l).symm ≪≫ whiskerRightIso γ l ≪≫
      whiskerLeftIso qW β.symm ≪≫ (α_ qW j (A.whiskerLeft g)).symm ≪≫
      whiskerRightIso (eqToIso (sliceExtensionMap_comp_inclusion hi hj qW).symm) (A.whiskerLeft g) ≪≫
      (α_ i (A.whiskerLeft t) (A.whiskerLeft g))
  refine ⟨strongTransIsoOfSliceRestriction (f₁ := f ≫ s) (f₂ := t ≫ g) hi η, ?_⟩
  intro T u x U
  rw [strongTransIsoOfSliceRestriction_hom_app (f₁ := f ≫ s) (f₂ := t ≫ g) hi η T u x]
  have eqApp {C : Type 1} [Bicategory.{0,0} C] {F G : C ⥤ᵖ Cat.{0,1}}
      {a b : F ⟶ G} (h : a = b) (U : C) (x : F.obj U) :
      ((eqToHom h).as.app U).toNatTrans.app x =
        eqToHom (congrArg (fun z : F ⟶ G => (z.app U).toFunctor.obj x) h) := by
    subst h
    rfl
  simp only [η, eqApp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    Functor.associator_hom_app, Functor.associator_inv_app, eqToIso.hom]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

end HodgeAtoms.Stack
