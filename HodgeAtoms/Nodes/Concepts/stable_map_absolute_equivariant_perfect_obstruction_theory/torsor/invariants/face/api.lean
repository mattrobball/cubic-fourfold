module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pullback comparison along a reflexivity 2-isomorphism is the identity. -/
theorem dmModuleFaceEtaleTwoIsoRefl {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    etalePullbackTwoIso hX hY (Iso.refl f) = Iso.refl _ := by
  have h := etalePullbackTwoIso_trans hX hY (Iso.refl f) (Iso.refl f)
  rw [Iso.refl_trans] at h
  ext M : 3
  have h' := congrArg (fun e => e.hom.app M) h
  simp only [Iso.trans_hom, NatTrans.comp_app] at h'
  have h'' := (Category.comp_id _).trans h'
  exact ((cancel_epi _).mp h'').symm

/-- The inverse of the comparison along an inverse 2-isomorphism is the forward
comparison. -/
theorem dmModuleFaceEtaleTwoIsoSymmInvApp {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    (etalePullbackTwoIso hX hY α.symm).inv.app M =
      (etalePullbackTwoIso hX hY α).hom.app M := by
  have hinv := Iso.inv_hom_id_app (etalePullbackTwoIso hX hY α.symm) M
  calc (etalePullbackTwoIso hX hY α.symm).inv.app M
      = (etalePullbackTwoIso hX hY α.symm).inv.app M ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = (etalePullbackTwoIso hX hY α.symm).inv.app M ≫
          ((etalePullbackTwoIso hX hY α.symm).hom.app M ≫
            (etalePullbackTwoIso hX hY α).hom.app M) := by
        have h2 : (etalePullbackTwoIso hX hY α.symm).hom.app M ≫
            (etalePullbackTwoIso hX hY α).hom.app M = 𝟙 _ := by
          have h := etalePullbackTwoIso_trans hX hY α.symm α
          rw [Iso.symm_self_id, dmModuleFaceEtaleTwoIsoRefl hX hY g] at h
          have h' := congrArg (fun e => e.hom.app M) h
          simpa only [Iso.trans_hom, NatTrans.comp_app, Iso.refl_hom,
            NatTrans.id_app] using h'.symm
        rw [h2]
    _ = ((etalePullbackTwoIso hX hY α.symm).inv.app M ≫
          (etalePullbackTwoIso hX hY α.symm).hom.app M) ≫
          (etalePullbackTwoIso hX hY α).hom.app M := (Category.assoc _ _ _).symm
    _ = (etalePullbackTwoIso hX hY α).hom.app M := by rw [hinv, Category.id_comp]

unseal dmModulePullback in
/-- The inverse of the square-of-cell comparison at a module is the composite of the
forward comparison for the lower side, the inverse two-cell comparison, and the inverse
composition comparison for the upper side. -/
theorem dmModuleSquareOfCell_inv_app {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (M : DifferentialStackModules X) :
    (dmModuleSquareOfCell q a p b cell hX hU hV hW).inv.app M =
      (dmModulePullbackComp b p hW hV hX).hom.app M ≫
        (etalePullbackTwoIso hX hW cell).inv.app M ≫
        (dmModulePullbackComp a q hW hU hX).inv.app M := by
  unfold dmModuleSquareOfCell
  rw [etalePullbackTwoIso_eq]
  erw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, NatTrans.comp_app]
  simp only [Category.assoc]

unseal dmModulePullback in
/-- The square-of-cell comparison at a module is the composite of the forward composition
comparison for the upper side, the two-cell comparison, and the inverse composition
comparison for the lower side. -/
theorem dmModuleSquareOfCell_hom_app {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (M : DifferentialStackModules X) :
    (dmModuleSquareOfCell q a p b cell hX hU hV hW).hom.app M =
      (dmModulePullbackComp a q hW hU hX).hom.app M ≫
        (etalePullbackTwoIso hX hW cell).hom.app M ≫
        (dmModulePullbackComp b p hW hV hX).inv.app M := by
  unfold dmModuleSquareOfCell
  rw [etalePullbackTwoIso_eq]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, NatTrans.comp_app]

end HodgeAtoms
