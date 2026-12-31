module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_dual_tensor_unit_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The small étale realization of the dual of a rank-one Cartesian finite locally free module on
a Deligne–Mumford stack is isomorphic to the transported internal-Hom dual of its small étale
realization. -/
theorem stackFiniteLocallyFree_toEtale_dual_iso {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    (N : StackFiniteLocallyFreeModule Z)
    (hN : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (N.pullback y).rank t = 1) :
    let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Z).inv
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N) ≅
      fromComm.obj (SheafOfModules.dual.{u + 1}
        (toComm.obj (stackFiniteLocallyFree_toEtale N)))) := by
  intro toComm fromComm
  let C_ring := structureSheafCommRing Z.toSchPseudofunctor
  let R_comm := TauCeti.SheafOfModules.ringCatSheaf C_ring
  let e := structureSheafComparison Z
  let L := toComm.obj (stackFiniteLocallyFree_toEtale N)
  let X := toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))
  have : HasPullbacks (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Z.toSchPseudofunctor
  have hRank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) 1 :=
    stackFiniteLocallyFree_toEtale_hasRank hZ N 1 hN
  have : TauCeti.SheafOfModules.IsInvertible.{u + 1} (stackFiniteLocallyFree_toEtale N) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale N) hRank
  have : TauCeti.SheafOfModules.IsInvertible.{u + 1} L :=
    isInvertible_restrictScalars_of_isIso e.hom (stackFiniteLocallyFree_toEtale N)
  have : IsIso ((ihom.ev L).app (SheafOfModules.unit R_comm)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible L
  let hY : SheafOfModules.dual.{u + 1} L ⊗ L ≅ 𝟙_ (SheafOfModules.{u + 1} R_comm) :=
    β_ (SheafOfModules.dual.{u + 1} L) L ≪≫
      asIso ((ihom.ev L).app (SheafOfModules.unit R_comm))
  have hUnit : toComm.obj (SheafOfModules.unit (structureSheaf Z.toSchPseudofunctor)) ≅
      𝟙_ (SheafOfModules.{u + 1} R_comm) := by
    have hpresheaf : PresheafOfModules.unit R_comm.obj ≅
        (PresheafOfModules.restrictScalars e.hom.hom).obj
          (PresheafOfModules.unit (structureSheaf Z.toSchPseudofunctor).obj) := by
      let E : ∀ W : (AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)ᵒᵖ,
          (R_comm.obj.obj W) ≃+* ((structureSheaf Z.toSchPseudofunctor).obj.obj W) :=
        fun W => (asIso (e.hom.hom.app W)).ringCatIsoToRingEquiv
      exact PresheafOfModules.isoMk
        (fun W => by
          let eLin : (R_comm.obj.obj W) ≃ₗ[R_comm.obj.obj W]
              ↥((ModuleCat.restrictScalars (E W).toRingHom).obj
                ↧((structureSheaf Z.toSchPseudofunctor).obj.obj W)) :=
            { toAddEquiv := (E W).toAddEquiv
              map_smul' := fun r m => by
                simp only [smul_eq_mul, ModuleCat.restrictScalars.smul_def, smul_eq_mul]
                exact (E W).map_mul r m }
          exact eLin.toModuleIso)
        (fun {W₁ W₂} g => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          have h := e.hom.hom.naturality g
          show (e.hom.hom.app W₂).hom ((R_comm.obj.map g).hom x) =
            (((structureSheaf Z.toSchPseudofunctor).obj.map g).hom ((e.hom.hom.app W₁).hom x))
          have h2 := congrArg
            (fun φ : (R_comm.obj.obj W₁) ⟶ ((structureSheaf Z.toSchPseudofunctor).obj.obj W₂) =>
              φ.hom x) h
          simp only [RingCat.hom_comp] at h2
          exact h2)
    exact { hom := ⟨hpresheaf.inv⟩
            inv := ⟨hpresheaf.hom⟩
            hom_inv_id := SheafOfModules.hom_ext hpresheaf.inv_hom_id
            inv_hom_id := SheafOfModules.hom_ext hpresheaf.hom_inv_id }
  obtain ⟨eTensor⟩ := stackFiniteLocallyFree_toEtale_tensor hZ (stackFiniteLocallyFree_dual N) N
  obtain ⟨eCarr⟩ := stackFiniteLocallyFree_dual_tensor_unit_carrierIso N hN
  obtain ⟨eUnit⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Z)
  let eToEtale : stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_dual N) N) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Z) :=
    { hom := stackFiniteLocallyFree_toEtaleMap eCarr.hom
      inv := stackFiniteLocallyFree_toEtaleMap eCarr.inv
      hom_inv_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, eCarr.hom_inv_id,
          stackFiniteLocallyFree_toEtaleMap_id]
      inv_hom_id := by
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, eCarr.inv_hom_id,
          stackFiniteLocallyFree_toEtaleMap_id] }
  let eTensorComm : toComm.obj (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_dual N) N)) ≅ X ⊗ L :=
    toComm.mapIso eTensor ≪≫
      (sheafRestrictEquiv e).counitIso.app _ ≪≫
      TauCeti.SheafOfModules.tensorProductIso C_ring X L ≪≫
      (X.tensorUnderlyingIso L).symm
  let hX : X ⊗ L ≅ 𝟙_ (SheafOfModules.{u + 1} R_comm) :=
    eTensorComm.symm ≪≫ toComm.mapIso (eToEtale ≪≫ eUnit) ≪≫ hUnit
  let eDual : X ≅ SheafOfModules.dual.{u + 1} L :=
    (ρ_ X).symm ≪≫ MonoidalCategory.tensorIso (Iso.refl X) hY.symm ≪≫
      (α_ X (SheafOfModules.dual.{u + 1} L) L).symm ≪≫
      MonoidalCategory.tensorIso (β_ X (SheafOfModules.dual.{u + 1} L)) (Iso.refl L) ≪≫
      α_ (SheafOfModules.dual.{u + 1} L) X L ≪≫
      MonoidalCategory.tensorIso (Iso.refl (SheafOfModules.dual.{u + 1} L)) hX ≪≫
      ρ_ (SheafOfModules.dual.{u + 1} L)
  exact ⟨(sheafRestrictEquiv e).unitIso.app _ ≪≫ fromComm.mapIso eDual⟩

end HodgeAtoms.Stack
