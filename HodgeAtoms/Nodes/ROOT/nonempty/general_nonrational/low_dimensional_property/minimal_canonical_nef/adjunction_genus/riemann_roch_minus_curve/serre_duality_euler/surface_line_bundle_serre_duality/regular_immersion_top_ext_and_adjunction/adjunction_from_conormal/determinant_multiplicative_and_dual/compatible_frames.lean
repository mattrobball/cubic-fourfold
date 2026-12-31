module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.RingedSpace.RestrictTransitive
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree
import StacksFrontier.AlgebraicGeometry.Modules.LocallySplitShortExact
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RestrictCompCoherence
import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- Transporting a frame generator along `W ≤ U` computes as restriction of sections. -/
private theorem frameGenVal_overMap {Y : Scheme} {Wo Uo : Y.Opens} (h : Wo ≤ Uo) {I : Type}
    (M : SheafOfModules Y.ringCatSheaf)
    (τ : SheafOfModules.free (R := Y.ringCatSheaf.over Uo) I ≅ M.over Uo) (j : I)
    (V : (Over Wo)ᵒᵖ) :
    ((M.over Wo).unitHomEquiv (SheafOfModules.ιFree j ≫
        (Stacks.SheafOfModules.overMapFreeIso Y.ringCatSheaf (homOfLE h) I ≪≫
          (SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).mapIso τ).hom)).val V
      = (M.val.map (V.unop.hom ≫ homOfLE h).op).hom
          (((M.over Uo).unitHomEquiv (SheafOfModules.ιFree j ≫ τ.hom)).val
            (Opposite.op (Over.mk (𝟙 Uo)))) := by
  have hι : SheafOfModules.ιFree j ≫
        (Stacks.SheafOfModules.overMapFreeIso Y.ringCatSheaf (homOfLE h) I ≪≫
          (SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).mapIso τ).hom
      = (SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).map
          (SheafOfModules.ιFree j ≫ τ.hom) := by
    rw [Iso.trans_hom, ← Category.assoc, Stacks.SheafOfModules.ιFree_overMapFreeIso_hom',
      Functor.mapIso_hom]
    exact (Functor.map_comp _ _ _).symm
  have step1 : ((M.over Wo).unitHomEquiv (SheafOfModules.ιFree j ≫
          (Stacks.SheafOfModules.overMapFreeIso Y.ringCatSheaf (homOfLE h) I ≪≫
            (SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).mapIso τ).hom)).val V
      = (((M.over Wo).unitHomEquiv
          ((SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).map
            (SheafOfModules.ιFree j ≫ τ.hom))).val V : (M.over Wo).val.obj V) :=
    congrArg (fun φ => ((M.over Wo).unitHomEquiv φ).val V) hι
  have step2 : (((M.over Wo).unitHomEquiv
          ((SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).map
            (SheafOfModules.ιFree j ≫ τ.hom))).val V : (M.over Wo).val.obj V)
      = ((((SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).map
            (SheafOfModules.ιFree j ≫ τ.hom)).val.app V
          (1 : (Y.ringCatSheaf.over Wo).obj.obj V)) : (M.over Wo).val.obj V) :=
    SheafOfModules.unitHomEquiv_apply_coe _ _ _
  have step3 : ((((SheafOfModules.overMap Y.ringCatSheaf (homOfLE h)).map
            (SheafOfModules.ιFree j ≫ τ.hom)).val.app V
          (1 : (Y.ringCatSheaf.over Wo).obj.obj V)) : (M.over Wo).val.obj V)
      = (((SheafOfModules.ιFree j ≫ τ.hom).val.app
          (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h)))
          (1 : (Y.ringCatSheaf.over Uo).obj.obj
            (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h))))) :
          (M.over Wo).val.obj V) :=
    Stacks.SheafOfModules.overMap_map_val_app Y.ringCatSheaf (homOfLE h) _ V _
  have step4 : (((SheafOfModules.ιFree j ≫ τ.hom).val.app
          (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h)))
          (1 : (Y.ringCatSheaf.over Uo).obj.obj
            (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h))))) :
          (M.over Wo).val.obj V)
      = (((M.over Uo).unitHomEquiv (SheafOfModules.ιFree j ≫ τ.hom)).val
          (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h))) :
          (M.over Wo).val.obj V) :=
    (SheafOfModules.unitHomEquiv_apply_coe _ _ _).symm
  have step5 : (((M.over Uo).unitHomEquiv (SheafOfModules.ιFree j ≫ τ.hom)).val
          (Opposite.op (Over.mk (V.unop.hom ≫ homOfLE h))) :
          (M.over Wo).val.obj V)
      = (M.val.map (V.unop.hom ≫ homOfLE h).op).hom
          (((M.over Uo).unitHomEquiv (SheafOfModules.ιFree j ≫ τ.hom)).val
            (Opposite.op (Over.mk (𝟙 Uo)))) :=
    (((M.over Uo).unitHomEquiv (SheafOfModules.ιFree j ≫ τ.hom)).property
      (Over.homMk (V.unop.hom ≫ homOfLE h) (by simp) :
        Over.mk (V.unop.hom ≫ homOfLE h) ⟶ Over.mk (𝟙 Uo)).op).symm
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
private theorem middleFrameOfSection {Y : Scheme} {W : Y.Opens} {r r' r'' : ℕ}
    (hr : r = r' + r'')
    {E' E E'' : SheafOfModules Y.ringCatSheaf} {f : E' ⟶ E} {g : E ⟶ E''} {hfg : f ≫ g = 0}
    (hseq : (ShortComplex.mk f g hfg).ShortExact)
    (τ' : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r')) ≅ E'.over W)
    (τ'' : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r'')) ≅ E''.over W)
    (σ : E''.over W ⟶ E.over W)
    (hσ : σ ≫ (SheafOfModules.overFunctor Y.ringCatSheaf W).map g = 𝟙 _) :
    ∃ e : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r)) ≅ E.over W,
      (∀ k : Fin r', SheafOfModules.ιFree (ULift.up k) ≫ τ'.hom ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf W).map f
          = SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ e.hom) ∧
      (∀ k : Fin r', SheafOfModules.ιFree
            (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ e.hom ≫
          (SheafOfModules.overFunctor Y.ringCatSheaf W).map g = 0) ∧
      (∀ k : Fin r'', SheafOfModules.ιFree
            (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫ e.hom ≫
          (SheafOfModules.overFunctor Y.ringCatSheaf W).map g
        = SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom) := by
  set S := ShortComplex.mk ((SheafOfModules.overFunctor Y.ringCatSheaf W).map f)
    ((SheafOfModules.overFunctor Y.ringCatSheaf W).map g)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg (fun φ : E' ⟶ E'' => (SheafOfModules.overFunctor Y.ringCatSheaf W).map φ) hfg).trans (Functor.map_zero _ _ _)))
      with hSdef
  have hS : S.ShortExact := Stacks.SheafOfModules.shortExact_map_overFunctor _ _ _ hseq
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact σ hσ hS.mono_f
  -- The middle frame: reindex by `Fin r' ⊕ Fin r''`, split as a biproduct.
  set eSum : ULift.{0} (Fin r) ≃ ULift.{0} (Fin r') ⊕ ULift.{0} (Fin r'') :=
    Equiv.ulift.trans ((finCongr hr).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))) with heSumdef
  have eSum_inl : ∀ k : Fin r',
      eSum (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k)))
        = Sum.inl (ULift.up k) := by
    intro k
    have hcast : Fin.cast hr (Fin.cast hr.symm (Fin.castAdd r'' k))
        = Fin.castAdd r'' k := by
      rw [Fin.cast_cast]; exact rfl
    simp [heSumdef, hcast, finSumFinEquiv_symm_apply_castAdd]
  have eSum_inr : ∀ k : Fin r'',
      eSum (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k)))
        = Sum.inr (ULift.up k) := by
    intro k
    have hcast : Fin.cast hr (Fin.cast hr.symm (Fin.natAdd r' k))
        = Fin.natAdd r' k := by
      rw [Fin.cast_cast]; exact rfl
    simp [heSumdef, hcast, finSumFinEquiv_symm_apply_natAdd]
  have hιinv_inl : ∀ a : ULift.{0} (Fin r'),
      SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) (Sum.inl a) ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫ Limits.coprod.inl := by
    intro a
    have h1 : SheafOfModules.freeMap (R := Y.ringCatSheaf.over W) Sum.inl ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = Limits.coprod.inl := by
      rw [← SheafOfModules.inl_freeSumIso_hom]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) (Sum.inl a) ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = (SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫
            SheafOfModules.freeMap (R := Y.ringCatSheaf.over W) Sum.inl) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv := by
          rw [SheafOfModules.ιFree_freeMap]
      _ = SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫ Limits.coprod.inl := by
          rw [Category.assoc, h1]
  have hιinv_inr : ∀ a : ULift.{0} (Fin r''),
      SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) (Sum.inr a) ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫ Limits.coprod.inr := by
    intro a
    have h1 : SheafOfModules.freeMap (R := Y.ringCatSheaf.over W) Sum.inr ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = Limits.coprod.inr := by
      rw [← SheafOfModules.inr_freeSumIso_hom]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) (Sum.inr a) ≫
          (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv
        = (SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫
            SheafOfModules.freeMap (R := Y.ringCatSheaf.over W) Sum.inr) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv := by
          rw [SheafOfModules.ιFree_freeMap]
      _ = SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) a ≫ Limits.coprod.inr := by
          rw [Category.assoc, h1]
  set efr : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r))
      ≅ E.over W :=
    (SheafOfModules.freeFunctor.mapIso eSum.toIso) ≪≫
      (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).symm ≪≫
      (Limits.biprod.isoCoprod _ _).symm ≪≫
      (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm with hefrdef
  have hchainhom : efr.hom = (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫
        (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
        (Limits.biprod.isoCoprod _ _).inv ≫
        (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv := by
    have hs0 : efr.hom = ((SheafOfModules.freeFunctor.mapIso eSum.toIso) ≪≫ (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).symm ≪≫ (Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom := congrArg Iso.hom hefrdef
    have hs1 : ((SheafOfModules.freeFunctor.mapIso eSum.toIso) ≪≫ (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).symm ≪≫ (Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom = (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).symm ≪≫ (Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom := Iso.trans_hom _ _
    have hs2 : (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).symm ≪≫ (Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom = (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ((Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom) :=
      congrArg (fun ψ => (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ψ)
        ((Iso.trans_hom _ _).trans
          (congrArg (fun ψ => ψ ≫ ((Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom) (Iso.symm_hom _)))
    have hs3 : (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ((Limits.biprod.isoCoprod _ _).symm ≪≫ (Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom)
        = (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ((Limits.biprod.isoCoprod _ _).inv ≫ ((Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom)) :=
      congrArg (fun ψ => (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ψ)
        (congrArg (fun ψ => (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ψ)
          ((Iso.trans_hom _ _).trans
            (congrArg (fun ψ => ψ ≫ ((Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom) (Iso.symm_hom _))))
    have hs4 : (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ((SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ((Limits.biprod.isoCoprod _ _).inv ≫ ((Limits.biprod.mapIso τ' τ'') ≪≫ sp.isoBinaryBiproduct.symm).hom))
        = (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ (Limits.biprod.isoCoprod _ _).inv ≫ (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
      congrArg (fun ψ => (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫ ψ)
        (congrArg (fun ψ => (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫ ψ)
          (congrArg (fun ψ => (Limits.biprod.isoCoprod _ _).inv ≫ ψ)
            ((Iso.trans_hom _ _).trans
              (congrArg (fun ψ => (Limits.biprod.mapIso τ' τ'').hom ≫ ψ) (Iso.symm_hom _)))))
    exact hs0.trans (hs1.trans (hs2.trans (hs3.trans hs4)))
  have hgen0 : ∀ j : ULift.{0} (Fin r),
      SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) j ≫
          (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom
        = SheafOfModules.ιFree (R := Y.ringCatSheaf.over W) (eSum j) := fun j => by simp
  have hgen1 : ∀ k : Fin r',
      SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ efr.hom
        = SheafOfModules.ιFree (ULift.up k) ≫ τ'.hom ≫ S.f := by
    intro k
    calc SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ efr.hom
        = SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫
            ((SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv) :=
          congrArg _ hchainhom
      _ = (SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫
            (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          (Category.assoc _ _ _).symm
      _ = SheafOfModules.ιFree (Sum.inl (ULift.up k)) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          congrArg (fun ψ => ψ ≫
              (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
              (Limits.biprod.isoCoprod _ _).inv ≫
              (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv)
            ((hgen0 _).trans (congrArg _ (eSum_inl k)))
      _ = (SheafOfModules.ιFree (ULift.up k) ≫ Limits.coprod.inl) ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun ψ => ψ ≫ (Limits.biprod.isoCoprod _ _).inv ≫
                (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv)
              (hιinv_inl (ULift.up k)))
      _ = SheafOfModules.ιFree (ULift.up k) ≫ τ'.hom ≫ S.f := by
          simp
  have hgen2 : ∀ k : Fin r'',
      SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫ efr.hom
        = SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom ≫ sp.s := by
    intro k
    calc SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫ efr.hom
        = SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫
            ((SheafOfModules.freeFunctor.mapIso eSum.toIso).hom ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv) :=
          congrArg _ hchainhom
      _ = (SheafOfModules.ιFree (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫
            (SheafOfModules.freeFunctor.mapIso eSum.toIso).hom) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          (Category.assoc _ _ _).symm
      _ = SheafOfModules.ιFree (Sum.inr (ULift.up k)) ≫
            (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          congrArg (fun ψ => ψ ≫
              (SheafOfModules.freeSumIso (R := Y.ringCatSheaf.over W) (ULift.{0} (Fin r')) (ULift.{0} (Fin r''))).inv ≫
              (Limits.biprod.isoCoprod _ _).inv ≫
              (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv)
            ((hgen0 _).trans (congrArg _ (eSum_inr k)))
      _ = (SheafOfModules.ιFree (ULift.up k) ≫ Limits.coprod.inr) ≫
            (Limits.biprod.isoCoprod _ _).inv ≫
            (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun ψ => ψ ≫ (Limits.biprod.isoCoprod _ _).inv ≫
                (Limits.biprod.mapIso τ' τ'').hom ≫ sp.isoBinaryBiproduct.inv)
              (hιinv_inr (ULift.up k)))
      _ = SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom ≫ sp.s := by
          simp
  refine ⟨efr, ⟨?_, ?_, ?_⟩⟩
  · intro k
    show SheafOfModules.ιFree (ULift.up k) ≫ τ'.hom ≫ S.f
        = SheafOfModules.ιFree
            (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ efr.hom
    rw [hgen1 k]
  · intro k
    show SheafOfModules.ιFree
          (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ efr.hom ≫ S.g = 0
    rw [← Category.assoc, hgen1 k]
    simp [S.zero]
  · intro k
    show SheafOfModules.ιFree
          (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫ efr.hom ≫ S.g
        = SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom
    rw [← Category.assoc, hgen2 k, Category.assoc, Category.assoc, sp.s_g, ← Category.assoc]
    exact Category.comp_id _

/-- A short exact sequence of locally free sheaves admits a common local frame cover adapted to
the inclusion and quotient maps. -/
@[blueprint "multiplicative_iso_compatible_frames"]
theorem determinant_multiplicative_iso_compatible_frames
    (Y : Scheme) (r r' r'' : ℕ) (E' E E'' : Y.Modules)
    (f : E' ⟶ E) (g : E ⟶ E'') (hfg : f ≫ g = 0)
    (hr : r = r' + r'')
    (hseq : ShortComplex.ShortExact (ShortComplex.mk f g hfg))
    (hE' : ∃ (I : Type) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r')) ≅ E'.over (U i)))
    (hE : ∃ (I : Type) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r)) ≅ E.over (U i)))
    (hE'' : ∃ (I : Type) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r'')) ≅ E''.over (U i))) :
    ∃ (I : Type) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∃ (e' : ∀ i, SheafOfModules.free
            (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r')) ≅ E'.over (U i))
        (e : ∀ i, SheafOfModules.free
            (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ E.over (U i))
        (e'' : ∀ i, SheafOfModules.free
            (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r'')) ≅ E''.over (U i)),
        ∀ i,
          let fU := (SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map f
          let gU := (SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map g
          (∀ k : Fin r',
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k) ≫
                (e' i).hom ≫ fU =
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
                  (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ (e i).hom) ∧
            (∀ k : Fin r',
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
                  (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫
                  (e i).hom ≫ gU = 0) ∧
            (∀ k : Fin r'',
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
                  (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫
                  (e i).hom ≫ gU =
                SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k) ≫
                  (e'' i).hom) := by
  classical
  obtain ⟨I', U', hU'cov, hE'⟩ := hE'
  obtain ⟨I'', U'', hU''cov, hE''⟩ := hE''
  have e'0 : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U' i))
        (ULift (Fin r')) ≅ E'.over (U' i) :=
    fun i => Classical.choice (hE' i)
  have e''0 : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U'' i))
        (ULift (Fin r'')) ≅ E''.over (U'' i) :=
    fun i => Classical.choice (hE'' i)
  -- Frame sections of `E''` over `U'' i''`.
  set gen0 : ∀ (i'' : I'') (k : Fin r''), E''.val.obj (Opposite.op (U'' i'')) := fun i'' k =>
    ((E''.over (U'' i'')).unitHomEquiv
      (SheafOfModules.ιFree (ULift.up k) ≫ (e''0 i'').hom)).val
        (Opposite.op (Over.mk (𝟙 (U'' i'')))) with hgen0
  -- Lift the frame sections of `E''`, restricted to `U' i' ⊓ U'' i''`, near any point.
  have key : ∀ (p : I' × I'') (x : {x : Y // x ∈ U' p.1 ⊓ U'' p.2}),
      ∃ (U : Y.Opens) (hU : U ≤ U' p.1 ⊓ U'' p.2) (_ : x.1 ∈ U)
        (b : Fin r'' → E.val.obj (Opposite.op U)),
        ∀ k, (g.val.app (Opposite.op U)).hom (b k)
          = (E''.presheaf.map (homOfLE hU).op).hom
              ((E''.val.map (homOfLE inf_le_right).op).hom (gen0 p.2 k)) :=
    fun p x => Stacks.AlgebraicGeometry.Scheme.Modules.exists_sections_lift g hseq.epi_g x.1 x.2
      (fun k => (E''.val.map (homOfLE inf_le_right).op).hom (gen0 p.2 k))
  choose Uf hUf hxUf bf hbf using key
  have hcov' : ∀ x : Y, ∃ i', x ∈ U' i' := fun x =>
    ((Opens.coversTop_iff ↥Y U').mp hU'cov).exists_mem x
  have hcov'' : ∀ x : Y, ∃ i'', x ∈ U'' i'' := fun x =>
    ((Opens.coversTop_iff ↥Y U'').mp hU''cov).exists_mem x
  have hcov : (Opens.grothendieckTopology Y).CoversTop
      (fun i : Σ p : I' × I'', {x : Y // x ∈ U' p.1 ⊓ U'' p.2} => Uf i.1 i.2) := by
    rw [Opens.coversTop_iff]
    refine TopologicalSpace.IsOpenCover.mk (top_unique fun x _ => ?_)
    obtain ⟨i', hi'⟩ := hcov' x
    obtain ⟨i'', hi''⟩ := hcov'' x
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨(i', i''), ⟨x, ⟨hi', hi''⟩⟩⟩, hxUf (i', i'') ⟨x, ⟨hi', hi''⟩⟩⟩
  -- The frame construction over each lifted open.
  have main : ∀ i : Σ p : I' × I'', {x : Y // x ∈ U' p.1 ⊓ U'' p.2},
      ∃ (e' : SheafOfModules.free (R := Y.ringCatSheaf.over (Uf i.1 i.2))
            (ULift (Fin r')) ≅ E'.over (Uf i.1 i.2))
        (e : SheafOfModules.free (R := Y.ringCatSheaf.over (Uf i.1 i.2))
            (ULift (Fin r)) ≅ E.over (Uf i.1 i.2))
        (e'' : SheafOfModules.free (R := Y.ringCatSheaf.over (Uf i.1 i.2))
            (ULift (Fin r'')) ≅ E''.over (Uf i.1 i.2)),
        let fU := (SheafOfModules.overFunctor Y.ringCatSheaf (Uf i.1 i.2)).map f
        let gU := (SheafOfModules.overFunctor Y.ringCatSheaf (Uf i.1 i.2)).map g
        (∀ k : Fin r',
          SheafOfModules.ιFree (R := Y.ringCatSheaf.over (Uf i.1 i.2)) (ULift.up k) ≫
              e'.hom ≫ fU =
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (Uf i.1 i.2))
                (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ e.hom) ∧
          (∀ k : Fin r',
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (Uf i.1 i.2))
                (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ e.hom ≫ gU = 0) ∧
          (∀ k : Fin r'',
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (Uf i.1 i.2))
                (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫ e.hom ≫ gU =
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (Uf i.1 i.2))
                  (ULift.up k) ≫ e''.hom) := by
    intro i
    obtain ⟨p, x⟩ := i
    set W := Uf p x with hWdef
    have hW0 : W ≤ U' p.1 ⊓ U'' p.2 := hUf p x
    have hW' : W ≤ U' p.1 := hW0.trans inf_le_left
    have hW'' : W ≤ U'' p.2 := hW0.trans inf_le_right
    set τ' : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r'))
        ≅ E'.over W :=
      Stacks.SheafOfModules.overMapFreeIso Y.ringCatSheaf (homOfLE hW') _ ≪≫
        (SheafOfModules.overMap Y.ringCatSheaf (homOfLE hW')).mapIso (e'0 p.1) with hτ'def
    set τ'' : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r''))
        ≅ E''.over W :=
      Stacks.SheafOfModules.overMapFreeIso Y.ringCatSheaf (homOfLE hW'') _ ≪≫
        (SheafOfModules.overMap Y.ringCatSheaf (homOfLE hW'')).mapIso (e''0 p.2) with hτ''def
    have hb' : ∀ k, (g.val.app (Opposite.op W)).hom (bf p x k)
        = (E''.val.map (homOfLE hW0).op).hom
            ((E''.val.map (homOfLE inf_le_right).op).hom (gen0 p.2 k)) :=
      fun k => hbf p x k
    -- The section of the restricted quotient given by the lifted frame sections.
    set σfree : SheafOfModules.free (R := Y.ringCatSheaf.over W) (ULift (Fin r''))
        ⟶ E.over W :=
      (E.over W).freeHomEquiv.symm
        (fun k => Stacks.SheafOfModules.overSectionsAlong (𝟙 W) (bf p x k.down)) with hσfreedef
    have hR : ∀ k, (E''.over W).unitHomEquiv
          (SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom)
        = Stacks.SheafOfModules.overSectionsAlong (homOfLE hW'') (gen0 p.2 k) := by
      intro k
      apply PresheafOfModules.sections_ext
      intro V
      exact frameGenVal_overMap hW'' E'' (e''0 p.2) (ULift.up k) V
    have ht_eq : ∀ k, Stacks.SheafOfModules.overSectionsAlong (homOfLE hW0)
          ((E''.val.map (homOfLE inf_le_right).op).hom (gen0 p.2 k))
        = Stacks.SheafOfModules.overSectionsAlong (homOfLE hW'') (gen0 p.2 k) := by
      intro k
      apply PresheafOfModules.sections_ext
      intro V
      show (E''.val.map (V.unop.hom ≫ homOfLE hW0).op).hom
            ((E''.val.map (homOfLE inf_le_right).op).hom (gen0 p.2 k))
          = (E''.val.map (V.unop.hom ≫ homOfLE hW'').op).hom (gen0 p.2 k)
      rw [← E''.val.map_comp_apply, ← op_comp]
      exact E''.val.congr_map_apply (Subsingleton.elim _ _) _
    have hmap_overSec : ∀ {Wo Uo : Y.Opens} (h : Wo ≤ Uo)
        {M N : SheafOfModules Y.ringCatSheaf} (p : M ⟶ N)
        (b : M.val.obj (Opposite.op Wo)) (s : N.val.obj (Opposite.op Uo)),
        (p.val.app (Opposite.op Wo)).hom b = (N.val.map (homOfLE h).op).hom s →
        SheafOfModules.sectionsMap
            ((SheafOfModules.overFunctor Y.ringCatSheaf Wo).map p)
            (Stacks.SheafOfModules.overSectionsAlong (𝟙 Wo) b)
          = Stacks.SheafOfModules.overSectionsAlong (homOfLE h) s := by
      intro Wo Uo h M N p b s hag
      apply PresheafOfModules.sections_ext
      intro V
      show (p.val.app (Opposite.op V.unop.left)).hom
            ((M.val.map (V.unop.hom ≫ 𝟙 Wo).op).hom b)
          = (N.val.map (V.unop.hom ≫ homOfLE h).op).hom s
      rw [Category.comp_id, PresheafOfModules.naturality_apply, hag,
        ← N.val.map_comp_apply, ← op_comp]

    have hσfree : σfree ≫ (SheafOfModules.overFunctor Y.ringCatSheaf W).map g
        = τ''.hom := by
      apply (E''.over W).freeHomEquiv.injective
      funext j
      obtain ⟨k⟩ := j
      rw [SheafOfModules.freeHomEquiv_comp_apply]
      show SheafOfModules.sectionsMap
            ((SheafOfModules.overFunctor Y.ringCatSheaf W).map g)
            ((E.over W).freeHomEquiv σfree (ULift.up k))
          = (E''.over W).unitHomEquiv (SheafOfModules.ιFree (ULift.up k) ≫ τ''.hom)
      rw [hσfreedef]
      simp only [Equiv.apply_symm_apply]
      rw [hR k, ← ht_eq k]
      exact hmap_overSec hW0 g (bf p x k) _ (hb' k)
    set σ : E''.over W ⟶ E.over W := τ''.inv ≫ σfree with hσdef
    have hσ : σ ≫ (SheafOfModules.overFunctor Y.ringCatSheaf W).map g = 𝟙 _ := by
      rw [hσdef, Category.assoc, hσfree, Iso.inv_hom_id]
    obtain ⟨e, he1, he2, he3⟩ := middleFrameOfSection hr hseq τ' τ'' σ hσ
    exact ⟨τ', e, τ'', he1, he2, he3⟩
  choose e' e e'' hcompat using main
  exact ⟨_, _, hcov, e', e, e'', hcompat⟩

end HodgeAtoms
