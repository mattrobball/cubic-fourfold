module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.free_generator_transport.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Transport of a free generator section along the reindexing isomorphism of free sheaves
and then along the pullback-of-free isomorphism: it is the pullback of the
corresponding generator on the base scheme. -/
@[blueprint "finiteLocallyFree_free_generator_transport"]
theorem finiteLocallyFree_free_generator_transport {D T : Scheme.{u}} (π : T ⟶ D)
    {I : Type u} [Fintype I] {ρ : ℕ} (eEquiv : I ≃ Fin ρ) (k : Fin ρ) :
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso π I).inv.hom.app ⊤).hom
      (((ObjectProperty.isoMk _
          ((CategoryTheory.eqToIso
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I)) ≪≫
            SheafOfModules.freeCongr (eEquiv.trans Equiv.ulift.symm) ≪≫
            (CategoryTheory.eqToIso
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
                (ULift (Fin ρ)))).symm)).inv.hom.app ⊤).hom
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
          (ULift (Fin ρ)) ⊤ (ULift.up k) 1)) =
    (((CategoryTheory.eqToIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I))).inv.app ⊤).hom
      ((Stacks.AlgebraicGeometry.pullbackGlobalSections π
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I).obj).hom
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
          I ⊤ (eEquiv.symm k) 1))) := by
  have hMor : SheafOfModules.ιFree (ULift.up k) ≫
        ((ObjectProperty.isoMk _
          ((CategoryTheory.eqToIso
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I)) ≪≫
            SheafOfModules.freeCongr (eEquiv.trans Equiv.ulift.symm) ≪≫
            (CategoryTheory.eqToIso
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
                (ULift (Fin ρ)))).symm)).inv.hom) ≫
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso π I).inv.hom =
      (AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso π).inv ≫
        (AlgebraicGeometry.Scheme.Modules.pullback π).map
          (SheafOfModules.ιFree (eEquiv.symm k)) ≫
        CategoryTheory.eqToHom
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I)).symm := by
    rw [pullbackFreeIso_def, ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
    erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom,
      Iso.trans_inv, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv]
    simp only [CategoryTheory.eqToIso, CategoryTheory.Iso.symm]
    erw [show (eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I).symm :
          SheafOfModules.free (R := T.ringCatSheaf) I ⟶
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T I).obj) = 𝟙 _ from
        eqToHom_refl _ _,
      show (eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
          (ULift (Fin ρ))) :
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free T (ULift (Fin ρ))).obj ⟶
            SheafOfModules.free (R := T.ringCatSheaf) (ULift (Fin ρ))) = 𝟙 _ from
        eqToHom_refl _ _]
    repeat erw [CategoryTheory.Category.id_comp]
    repeat erw [CategoryTheory.Category.comp_id]
    simp only [SheafOfModules.freeCongr, Functor.mapIso_inv, SheafOfModules.freeFunctor_map]
    have hfree : SheafOfModules.ιFree (R := T.ringCatSheaf) (ULift.up k) ≫
          SheafOfModules.freeMap ⇑(ConcreteCategory.hom
            (eEquiv.trans Equiv.ulift.symm).toIso.inv) =
        SheafOfModules.ιFree (R := T.ringCatSheaf) (eEquiv.symm k) :=
      SheafOfModules.ιFree_freeMap _ _
    repeat erw [← CategoryTheory.Category.assoc]
    erw [hfree]
    refine Eq.trans (congrArg (· ≫ CategoryTheory.eqToHom
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I)).symm)
      (AlgebraicGeometry.Scheme.Modules.ιFree_pullbackObjFreeIso_inv π (eEquiv.symm k))) ?_
    rfl
  have step2 : ((((SheafOfModules.ιFree (ULift.up k) ≫
          ((ObjectProperty.isoMk _
            ((CategoryTheory.eqToIso
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T I)) ≪≫
              SheafOfModules.freeCongr (eEquiv.trans Equiv.ulift.symm) ≪≫
              (CategoryTheory.eqToIso
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj T
                  (ULift (Fin ρ)))).symm)).inv.hom) ≫
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackFreeIso π I).inv.hom) :
        (𝟙_ T.Modules) ⟶
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback π).obj
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I)).obj).app ⊤).hom
        (1 : Γ(T, ⊤))) =
      (((CategoryTheory.eqToIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj π
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I))).inv.app ⊤).hom
        ((Stacks.AlgebraicGeometry.pullbackGlobalSections π
            (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free D I).obj).hom
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsι
            I ⊤ (eEquiv.symm k) 1))) := by
    erw [hMor]
    simp only [Scheme.Modules.Hom.comp_app]
    erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
      AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_inv_app_one,
      AlgebraicGeometry.Scheme.Hom.pullbackSections_apply,
      Stacks.AlgebraicGeometry.pullbackGlobalSections_natural,
      Stacks.AlgebraicGeometry.pullbackGlobalSections_eq_unit]
    rfl
  exact step2

end HodgeAtoms.Stack
