module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Lift a total functor through an ambient model, retaining the base equation for
the comparison square. The functor need not be an equivalence. -/
theorem exists_chartMap_of_totalFunctor {W Ecal M : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom W M)
    (p : StackInGroupoids.Hom Ecal M)
    {S : Type*} [Category* S] {B0 : Type*} [Category* B0]
    (π : S ⥤ B0)
    (bc : M.toSchPseudofunctor.CoGrothendieck ⥤ B0) (hbc : bc.FullyFaithful)
    (Psi0 : W.toSchPseudofunctor.CoGrothendieck ⥤ S)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ S)
    (hModel : model.functor ⋙ π ≅ Pseudofunctor.CoGrothendieck.map p ⋙ bc)
    (hPsi : Psi0 ⋙ π ≅
      Pseudofunctor.CoGrothendieck.map i ⋙ bc) :
    ∃ (w : StackInGroupoids.Hom W Ecal)
      (tau : Pseudofunctor.CoGrothendieck.map w ⋙ model.functor ≅ Psi0)
      (cell : w ≫ p ≅ i),
      ∀ y : W.toSchPseudofunctor.CoGrothendieck,
        π.map (tau.hom.app y) ≫ hPsi.hom.app y =
          hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w).obj y) ≫
            bc.map (totalModificationComponent cell y).hom := by
  let Ψ : W.toSchPseudofunctor.CoGrothendieck ⥤ Ecal.toSchPseudofunctor.CoGrothendieck :=
    Psi0 ⋙ model.inverse
  let hModelInv : model.inverse ⋙ (Pseudofunctor.CoGrothendieck.map p ⋙ bc) ≅
      model.inverse ⋙ (model.functor ⋙ π) :=
    (Functor.isoWhiskerLeft model.inverse hModel).symm
  let hCounitπ : model.inverse ⋙ (model.functor ⋙ π) ≅ π :=
    Functor.isoWhiskerRight model.counitIso π
  let hMid : (Ψ ⋙ Pseudofunctor.CoGrothendieck.map p) ⋙ bc ≅ Psi0 ⋙ π :=
    Functor.isoWhiskerLeft Psi0 (hModelInv ≪≫ hCounitπ)
  let ζBas : (Ψ ⋙ Pseudofunctor.CoGrothendieck.map p) ⋙ bc ≅
      Pseudofunctor.CoGrothendieck.map i ⋙ bc :=
    hMid ≪≫ hPsi
  let wff : ((Functor.whiskeringRight W.toSchPseudofunctor.CoGrothendieck
      M.toSchPseudofunctor.CoGrothendieck B0).obj bc).FullyFaithful :=
    hbc.whiskeringRight W.toSchPseudofunctor.CoGrothendieck
  let ζ : Ψ ⋙ Pseudofunctor.CoGrothendieck.map p ≅
      Pseudofunctor.CoGrothendieck.map i :=
    wff.preimageIso ζBas
  have hζ_map : ∀ x, bc.map (ζ.hom.app x) = ζBas.hom.app x := by
    intro x
    simp [wff, ζ]
  let over : Ψ ⋙ Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor ≅
      Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor :=
    Functor.isoWhiskerRight ζ (Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor)
  let w0 : W.toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor :=
    HodgeAtoms.strongTransOfFibredFunctor
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  let e0 : Pseudofunctor.CoGrothendieck.map w0 ≅ Ψ :=
    HodgeAtoms.strongTransOfFibredFunctorIso
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  have he0_base : ∀ x, (Pseudofunctor.CoGrothendieck.forget Ecal.toSchPseudofunctor).map
      (e0.hom.app x) ≫ over.hom.app x = 𝟙 x.base :=
    HodgeAtoms.strongTransOfFibredFunctorIso_base
      (fun U => (inferInstance : IsGroupoid (Ecal.toSchPseudofunctor.obj ⟨U⟩))) Ψ over
  let tau : Pseudofunctor.CoGrothendieck.map w0 ⋙ model.functor ≅ Psi0 :=
    Functor.isoWhiskerRight e0 model.functor ≪≫
      Functor.isoWhiskerLeft Psi0 model.counitIso
  let etaTotal : Pseudofunctor.CoGrothendieck.map (w0 ≫ p) ≅
      Pseudofunctor.CoGrothendieck.map i :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq w0 p) ≪≫
      Functor.isoWhiskerRight e0 (Pseudofunctor.CoGrothendieck.map p) ≪≫ ζ
  have hMid_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      hMid.hom.app x =
        hModel.inv.app (Ψ.obj x) ≫
          π.map (model.counitIso.hom.app (Psi0.obj x)) := by
    intro x
    simp [hMid, hModelInv, hCounitπ]
    exact Category.id_comp _
  have hζBas_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      hModel.hom.app (Ψ.obj x) ≫ ζBas.hom.app x =
        π.map (model.counitIso.hom.app (Psi0.obj x)) ≫ hPsi.hom.app x := by
    intro x
    have hcomp : ζBas.hom.app x = hMid.hom.app x ≫ hPsi.hom.app x := by
      simp [ζBas]
    calc
      hModel.hom.app (Ψ.obj x) ≫ ζBas.hom.app x
          = hModel.hom.app (Ψ.obj x) ≫ (hMid.hom.app x ≫ hPsi.hom.app x) := by rw [hcomp]
      _ = hModel.hom.app (Ψ.obj x) ≫
            ((hModel.inv.app (Ψ.obj x) ≫
              π.map (model.counitIso.hom.app (Psi0.obj x))) ≫ hPsi.hom.app x) := by
              rw [hMid_app x]
      _ = (hModel.hom.app (Ψ.obj x) ≫ hModel.inv.app (Ψ.obj x)) ≫
            (π.map (model.counitIso.hom.app (Psi0.obj x)) ≫ hPsi.hom.app x) := by
              simp only [Category.assoc]
      _ = π.map (model.counitIso.hom.app (Psi0.obj x)) ≫ hPsi.hom.app x := by
              rw [hModel.hom_inv_id_app (Ψ.obj x), Category.id_comp]
  have htau_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      tau.hom.app x =
        model.functor.map (e0.hom.app x) ≫
          model.counitIso.hom.app (Psi0.obj x) := by
    intro x
    simp [tau]
  have heta_app : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      etaTotal.hom.app x =
        (Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x) ≫
          ζ.hom.app x := by
    intro x
    simp [etaTotal]
  have heta_base : ∀ x, (etaTotal.hom.app x).base = 𝟙 x.base := by
    intro x
    have hE0Base : (e0.hom.app x).base = over.inv.app x := by
      have h' : (e0.hom.app x).base ≫ over.hom.app x = 𝟙 x.base := he0_base x
      apply (cancel_mono (over.hom.app x)).1
      rw [h']
      exact (over.inv_hom_id_app x).symm
    have hbase_comp :
        ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x) ≫
          ζ.hom.app x).base = 𝟙 x.base := by
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
      have hmapbase :
          ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app x)).base =
            (e0.hom.app x).base := rfl
      have hζbase : (ζ.hom.app x).base = over.hom.app x := rfl
      rw [hmapbase, hζbase, hE0Base, over.inv_hom_id_app x]
      rfl
    rw [heta_app x]
    exact hbase_comp
  obtain ⟨cell, hcell⟩ := HodgeAtoms.Stack.exists_strongTransIso_of_total
    (α := w0 ≫ p) (β := i) etaTotal heta_base
  have hcell_y : ∀ x : W.toSchPseudofunctor.CoGrothendieck,
      (HodgeAtoms.Stack.totalModificationComponent cell x).hom = etaTotal.hom.app x := by
    intro x
    rw [HodgeAtoms.Stack.totalModificationComponent_hom]
    exact hcell x.base x.fiber
  have heq : ∀ y : W.toSchPseudofunctor.CoGrothendieck,
      π.map (tau.hom.app y) ≫ hPsi.hom.app y =
        hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
          bc.map (totalModificationComponent cell y).hom := by
    intro y
    calc
      π.map (tau.hom.app y) ≫ hPsi.hom.app y
          = π.map (model.functor.map (e0.hom.app y)) ≫
              (π.map (model.counitIso.hom.app (Psi0.obj y)) ≫ hPsi.hom.app y) := by
                rw [htau_app y, Functor.map_comp, Category.assoc]
      _ = π.map (model.functor.map (e0.hom.app y)) ≫
              (hModel.hom.app (Ψ.obj y) ≫ bc.map (ζ.hom.app y)) := by
                rw [← hζBas_app y, hζ_map y]
      _ = (π.map (model.functor.map (e0.hom.app y)) ≫ hModel.hom.app (Ψ.obj y)) ≫
              bc.map (ζ.hom.app y) := by rw [Category.assoc]
      _ = (hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app y))) ≫
              bc.map (ζ.hom.app y) := by
                have hnat := hModel.hom.naturality (e0.hom.app y)
                simp only [Functor.comp_map] at hnat
                exact congrArg (fun m => m ≫ bc.map (ζ.hom.app y)) hnat
      _ = hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map ((Pseudofunctor.CoGrothendieck.map p).map (e0.hom.app y) ≫
                ζ.hom.app y) := by
                rw [Functor.map_comp, Category.assoc]
      _ = hModel.hom.app ((Pseudofunctor.CoGrothendieck.map w0).obj y) ≫
              bc.map (totalModificationComponent cell y).hom := by
                rw [hcell_y y, heta_app y]
  exact ⟨w0, tau, cell, heq⟩

end HodgeAtoms.Stack
