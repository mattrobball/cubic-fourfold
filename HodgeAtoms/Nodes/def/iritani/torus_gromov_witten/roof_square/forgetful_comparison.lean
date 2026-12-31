module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cancel.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_comp_components

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Descend a family comparison to the prestable stack, preserving
the identification on every test. -/
theorem sliceForgetfulComparison {B : Scheme.{0}} (n : ℕ)
    {A D : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : A ⟶ D) :
    let M := (Over.forget B).op.toPseudofunctor.comp (markedCurveStack.{0} n)
    let N := (Over.forget B).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
    let L := markedCurveStackLiftToFamilies n B
    ∀ (p : A ⟶ M) (q : D ⟶ M)
      (P : A.comp catULift.{1} ⟶ N) (Q : D.comp catULift.{1} ⟶ N)
      (m : liftStrongTrans.{1} p ≫ L ≅ P)
      (r : liftStrongTrans.{1} q ≫ L ≅ Q)
      (i : liftStrongTrans.{1} α ≫ Q ≅ P),
      ∃ e : α ≫ q ≅ p, ∀ T (x : A.obj T),
        (L.app T).toFunctor.map (ULift.up ((e.hom.as.app T).toNatTrans.app x)) ≫
          (m.hom.as.app T).toNatTrans.app x =
        (r.hom.as.app T).toNatTrans.app ((α.app T).toFunctor.obj x) ≫
          (i.hom.as.app T).toNatTrans.app x := by
  intro M N L p q P Q m r i
  obtain ⟨c, hc⟩ := liftStrongTrans_vcomp_components.{1} α q
  let k := liftStrongTrans.{1} α
  let z : liftStrongTrans.{1} (α ≫ q) ≫ L ≅ liftStrongTrans.{1} p ≫ L :=
    whiskerRightIso c L ≪≫ (α_ k (liftStrongTrans.{1} q) L) ≪≫
      whiskerLeftIso k r ≪≫ i ≪≫ m.symm
  obtain ⟨u, hu⟩ := strongTrans_postcomp_components L
    (markedCurveStackLiftToFamilies_full n B) (markedCurveStackLiftToFamilies_faithful n B)
    _ _ z
  obtain ⟨e, he⟩ := liftStrongTrans_iso_descend _ _ u
  refine ⟨e, fun T x => ?_⟩
  rw [he]
  change (L.app T).toFunctor.map ((u.hom.as.app T).toNatTrans.app x) ≫ _ = _
  rw [hu]
  simp only [z, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_toNatTrans, Functor.associator_hom_app,
    (hc T x).1, Category.assoc]
  have h := congrArg (fun w => (w.as.app T).toNatTrans.app x) m.inv_hom_id
  change (m.inv.as.app T).toNatTrans.app x ≫ (m.hom.as.app T).toNatTrans.app x = 𝟙 _ at h
  erw [h, Category.comp_id, Category.id_comp]
  exact (congrArg (· ≫ (r.hom.as.app T).toNatTrans.app ((k.app T).toFunctor.obj x) ≫
    (i.hom.as.app T).toNatTrans.app x) ((L.app T).toFunctor.map_id _)).trans (Category.id_comp _)

end HodgeAtoms.Stack
