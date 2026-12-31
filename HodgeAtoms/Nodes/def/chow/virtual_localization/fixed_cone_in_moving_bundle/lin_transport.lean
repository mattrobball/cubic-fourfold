module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.naturality_of_eq
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.etale_to_carrier_iso
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api

/-!
# Transporting `IsLabelledQuotientModuleLinearization` along a carrier isomorphism

1. `isQuotientModuleLinearization_of_carrierIso`: transport of
   `IsQuotientModuleLinearization` along a carrier isomorphism `e : D₁.carrier ≅ D₂.carrier`.
2. `isLabelledQuotientModuleLinearization_of_carrierIso`: transport of
   `IsLabelledQuotientModuleLinearization` along a carrier isomorphism.
3. `isLabelledQuotientModuleLinearization_dual_dual`: specialization to
   `N := stackFiniteLocallyFree_dual D` via `stackFiniteLocallyFree_bidualCarrierIso`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Transport `IsQuotientModuleLinearization` along a carrier isomorphism
`e : D₁.carrier ≅ D₂.carrier`. -/
theorem isQuotientModuleLinearization_of_carrierIso
    {F Q P : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F Q)
    (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    {D₁ D₂ : StackFiniteLocallyFreeModule Q} (e : D₁.carrier ≅ D₂.carrier)
    (M : DifferentialStackModules F)
    (ε₁ : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D₁)) ≅ M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (hLin : IsQuotientModuleLinearization t p a hF hP D₁ M ε₁ cell lin)
    (eEt : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D₁)) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D₂)))
    (heEt_hom : eEt.hom =
      (SheafOfModules.restrictScalars (structureSheafComparison F).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t e.hom)))
    (heEt_inv : eEt.inv =
      (SheafOfModules.restrictScalars (structureSheafComparison F).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t e.inv))) :
    IsQuotientModuleLinearization t p a hF hP D₂ M (eEt.symm ≪≫ ε₁) cell lin := by
  rw [isQuotientModuleLinearization_iff] at hLin
  obtain ⟨c₁, hCart, hc₁, hEq⟩ := hLin
  let c₂ : (stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback t D₂)).carrier ⟶
      (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t D₂)).carrier :=
    stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₂
  have hc₂ : IsStackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₂ c₂ :=
    isStackModuleCellMap_stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₂
  have hc₁_eq : c₁ = stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₁ := by
    have hc₁' := (isStackModuleCellMap_iff (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₁ c₁).mp hc₁
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro y
    apply ModuleCat.hom_ext
    ext x
    rw [stackModuleCellMap_val_app (W := P) (F := F) (Z := F) (X := Q)
      p t a t cell D₁ y]
    exact hc₁' y.unop x
  have hNatCell : stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) a
        (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom) ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₂ =
      c₁ ≫ stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
        (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom) := by
    rw [hc₁_eq]
    exact stackModuleCellMap_natural (W := P) (F := F) (Z := F) (X := Q)
      (D₁ := D₁) (D₂ := D₂) p t a t cell e.hom
  have hNatCellInv : stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) a
        (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.inv) ≫
        c₁ =
      stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D₂ ≫
        stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.inv) := by
    rw [hc₁_eq]
    exact stackModuleCellMap_natural (W := P) (F := F) (Z := F) (X := Q)
      (D₁ := D₂) (D₂ := D₁) p t a t cell e.inv
  rw [isQuotientModuleLinearization_iff]
  refine ⟨c₂, hCart, hc₂, ?_⟩
  let cmp (D : StackFiniteLocallyFreeModule Q) (g : StackInGroupoids.Hom P F) :
      (dmModulePullback g hF hP).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback t D))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
          (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback g
              (stackFiniteLocallyFree_pullback t D))) := by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hF hP
      (stackFiniteLocallyFree_pullback t D)
  set c1Cell := (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        c₁) with hc1Cell
  set c2Cell := (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        c₂) with hc2Cell
  set aCell := (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) a
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom))) with haCell
  set pCell := (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom))) with hpCell
  set pCellInv := (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
      (stackFiniteLocallyFree_toEtaleMap (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.inv))) with hpCellInv
  have hEq' := hEq
  have hCongA := congrArg (fun x => (dmModulePullback a hF hP).map x ≫ cmp D₂ a) heEt_hom
  have hNatAspec :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq
      a hF hP (dmModulePullback a hF hP) (dmModulePullback_def a hF hP)
      (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom)
  have hNatA : (dmModulePullback a hF hP).map eEt.hom ≫
        cmp D₂ a =
      cmp D₁ a ≫ aCell :=
    hCongA.trans hNatAspec
  have hCongP := congrArg (fun x => (dmModulePullback p hF hP).map x ≫ cmp D₁ p) heEt_inv
  have hNatPspec :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq
      p hF hP (dmModulePullback p hF hP) (dmModulePullback_def p hF hP)
      (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.inv)
  have hNatP : (dmModulePullback p hF hP).map eEt.inv ≫
        cmp D₁ p =
      cmp D₂ p ≫ pCellInv :=
    hCongP.trans hNatPspec
  have hToEtCell : aCell ≫ c2Cell = c1Cell ≫ pCell := by
    rw [haCell, hc2Cell, hc1Cell, hpCell]
    rw [← Functor.map_comp, ← Functor.map_comp]
    rw [← stackFiniteLocallyFree_toEtaleMap_comp (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (M₂ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))]
    rw [← stackFiniteLocallyFree_toEtaleMap_comp (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) a
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₂ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))]
    rw [hNatCell]
  have hId : pCellInv ≫ pCell = 𝟙 _ := by
    rw [hpCellInv, hpCell, ← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp (Y := P)
        (M₀ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))
        (M₁ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₁))
        (M₂ := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))]
    have hId' : stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.inv) ≫
        stackFiniteLocallyFree_pullbackMap (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackMap (W := F) (Z := Q) t e.hom) = 𝟙 _ := by
      rw [← stackFiniteLocallyFree_pullbackCarrierIso_inv (W := F) (Z := Q) t e,
        ← stackFiniteLocallyFree_pullbackCarrierIso_hom (W := F) (Z := Q) t e,
        ← stackFiniteLocallyFree_pullbackCarrierIso_inv (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackCarrierIso (W := F) (Z := Q) t e),
        ← stackFiniteLocallyFree_pullbackCarrierIso_hom (W := P) (Z := F) p
          (stackFiniteLocallyFree_pullbackCarrierIso (W := F) (Z := Q) t e)]
      exact (stackFiniteLocallyFree_pullbackCarrierIso (W := P) (Z := F) p
        (stackFiniteLocallyFree_pullbackCarrierIso (W := F) (Z := Q) t e)).inv_hom_id
    rw [hId', stackFiniteLocallyFree_toEtaleMap_id (Y := P)
        (M := stackFiniteLocallyFree_pullback (Z := P) (Y := F) p
          (stackFiniteLocallyFree_pullback (Z := F) (Y := Q) t D₂))]
    exact CategoryTheory.Functor.map_id _ _
  have key : ∀ {C : Type (u+2)} [Category.{u+1, u+2} C]
      {Xp₂ Xp₁ Xa₂ Xa₁ pM aM Zp₁ Zp₂ Za₁ Za₂ : C}
      (ep_inv : Xp₂ ⟶ Xp₁) (pε : Xp₁ ⟶ pM) (lin_hom : pM ⟶ aM)
      (aεinv : aM ⟶ Xa₁) (ea_hom : Xa₁ ⟶ Xa₂)
      (cmpP1 : Xp₁ ⟶ Zp₁) (cmpP2 : Xp₂ ⟶ Zp₂)
      (cmpA1 : Xa₁ ⟶ Za₁) (cmpA2 : Xa₂ ⟶ Za₂)
      (pCell : Zp₁ ⟶ Zp₂) (pCellInv : Zp₂ ⟶ Zp₁) (aCell : Za₁ ⟶ Za₂)
      (c1 : Za₁ ⟶ Zp₁) (c2 : Za₂ ⟶ Zp₂),
      ea_hom ≫ cmpA2 = cmpA1 ≫ aCell →
      ep_inv ≫ cmpP1 = cmpP2 ≫ pCellInv →
      aCell ≫ c2 = c1 ≫ pCell →
      pε ≫ lin_hom ≫ aεinv ≫ cmpA1 ≫ c1 = cmpP1 →
      pCellInv ≫ pCell = 𝟙 Zp₂ →
      ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ ea_hom ≫ cmpA2 ≫ c2 = cmpP2 := by
    intro C _ Xp₂ Xp₁ Xa₂ Xa₁ pM aM Zp₁ Zp₂ Za₁ Za₂
      ep_inv pε lin_hom aεinv ea_hom cmpP1 cmpP2 cmpA1 cmpA2
      pCell pCellInv aCell c1 c2 hNatA hNatP hToEtCell hEq hId
    calc ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ ea_hom ≫ cmpA2 ≫ c2
        = ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ (ea_hom ≫ cmpA2) ≫ c2 := by
          simp only [Category.assoc]
      _ = ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ (cmpA1 ≫ aCell) ≫ c2 := by
          rw [hNatA]
      _ = ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ cmpA1 ≫ (aCell ≫ c2) := by
          simp only [Category.assoc]
      _ = ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ cmpA1 ≫ (c1 ≫ pCell) := by
          rw [hToEtCell]
      _ = ep_inv ≫ pε ≫ lin_hom ≫ aεinv ≫ cmpA1 ≫ c1 ≫ pCell := by
          rfl
      _ = ep_inv ≫ (pε ≫ lin_hom ≫ aεinv ≫ cmpA1 ≫ c1) ≫ pCell := by
          simp only [Category.assoc]
      _ = ep_inv ≫ cmpP1 ≫ pCell := by rw [hEq]
      _ = (ep_inv ≫ cmpP1) ≫ pCell := by simp only [Category.assoc]
      _ = (cmpP2 ≫ pCellInv) ≫ pCell := by rw [hNatP]
      _ = cmpP2 := by rw [Category.assoc, hId, Category.comp_id]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.map_comp, Category.assoc]
  exact key (ep_inv := (dmModulePullback p hF hP).map eEt.inv)
    (pε := (dmModulePullback p hF hP).map ε₁.hom)
    (lin_hom := lin.hom)
    (aεinv := (dmModulePullback a hF hP).map ε₁.inv)
    (ea_hom := (dmModulePullback a hF hP).map eEt.hom)
    (cmpP1 := cmp D₁ p) (cmpP2 := cmp D₂ p)
    (cmpA1 := cmp D₁ a) (cmpA2 := cmp D₂ a)
    (pCell := pCell)
    (pCellInv := pCellInv)
    (aCell := aCell)
    (c1 := c1Cell)
    (c2 := c2Cell)
    hNatA hNatP hToEtCell hEq' hId



/-- Transport `IsLabelledQuotientModuleLinearization` along a carrier isomorphism
`e : D₁.carrier ≅ D₂.carrier`. -/
theorem isLabelledQuotientModuleLinearization_of_carrierIso
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (eG : T ≅ G)
    (hF : IsDeligneMumford (OnBase F).X)
    (hP : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    {D₁ D₂ : StackFiniteLocallyFreeModule
      (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X}
    (e : D₁.carrier ≅ D₂.carrier)
    (M : DifferentialStackModules (OnBase F).X)
    (ε₁ : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).left D₁)) ≅ M)
    (lin : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hP).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction T F).smul hF hP).obj M)
    (hLin : IsLabelledQuotientModuleLinearization G F T eG hF hP D₁ M ε₁ lin) :
    let t := (stackActionQuotientAtlasMap G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    let eEt : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D₁)) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D₂)) :=
      (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).mapIso
        (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
          (stackFiniteLocallyFree_pullbackCarrierIso t e))
    IsLabelledQuotientModuleLinearization G F T eG hF hP D₂ M (eEt.symm ≪≫ ε₁) lin := by
  intro t eEt
  have heEt_hom : eEt.hom = (SheafOfModules.restrictScalars (structureSheafComparison
      (OnBase F).X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t e.hom)) := by
    show (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).map
        ((stackFiniteLocallyFree_toEtaleIso_of_carrierIso
          (stackFiniteLocallyFree_pullbackCarrierIso t e)).hom) = _
    rw [stackFiniteLocallyFree_toEtaleIso_of_carrierIso_hom,
      stackFiniteLocallyFree_pullbackCarrierIso_hom t e]
  have heEt_inv : eEt.inv = (SheafOfModules.restrictScalars (structureSheafComparison
      (OnBase F).X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t e.inv)) := by
    show (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).map
        ((stackFiniteLocallyFree_toEtaleIso_of_carrierIso
          (stackFiniteLocallyFree_pullbackCarrierIso t e)).inv) = _
    rw [stackFiniteLocallyFree_toEtaleIso_of_carrierIso_inv,
      stackFiniteLocallyFree_pullbackCarrierIso_inv t e]
  obtain ⟨w, hLin⟩ :=
    (isLabelledQuotientModuleLinearization_iff G F T eG hF hP D₁ M ε₁ lin).mp hLin
  exact (isLabelledQuotientModuleLinearization_iff G F T eG hF hP D₂ M
      (eEt.symm ≪≫ ε₁) lin).mpr
    ⟨w, isQuotientModuleLinearization_of_carrierIso
      (F := (OnBase F).X)
      (Q := (stackActionQuotient G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
      (P := (groupSchemeActionProduct T.X (OnBase F)).X)
      (D₁ := D₁) (D₂ := D₂)
      (stackActionQuotientAtlasMap G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul hF hP e M ε₁ lin w.cell hLin
      eEt heEt_hom heEt_inv⟩

/-- Specialization of `isLabelledQuotientModuleLinearization_of_carrierIso` to the
bidual, using `stackFiniteLocallyFree_bidualCarrierIso`. -/
theorem isLabelledQuotientModuleLinearization_dual_dual
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (eG : T ≅ G)
    (hF : IsDeligneMumford (OnBase F).X)
    (hP : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (D : StackFiniteLocallyFreeModule
      (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
    (M : DifferentialStackModules (OnBase F).X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).left D)) ≅ M)
    (lin : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hP).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction T F).smul hF hP).obj M)
    (hLin : IsLabelledQuotientModuleLinearization G F T eG hF hP D M ε lin) :
    let N := stackFiniteLocallyFree_dual D
    let t := (stackActionQuotientAtlasMap G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
    let eEt := (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).mapIso
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (stackFiniteLocallyFree_pullbackCarrierIso t (stackFiniteLocallyFree_bidualCarrierIso D)))
    IsLabelledQuotientModuleLinearization G F T eG hF hP
      (stackFiniteLocallyFree_dual N) M (eEt.symm ≪≫ ε) lin :=
  isLabelledQuotientModuleLinearization_of_carrierIso G F T eG hF hP
    (stackFiniteLocallyFree_bidualCarrierIso D) M ε lin hLin


end HodgeAtoms
