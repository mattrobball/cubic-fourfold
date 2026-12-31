module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_e_line_bundle_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

private theorem stackFiniteLocallyFree_pullback_tensor_toEtale_iso
    {X' X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (F M : StackFiniteLocallyFreeModule X) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)) ≅
      stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M))) := by
  have hmap : ∀ {y' y : X'.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val.obj
        (op y)),
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val.map
          f.op s =
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M)).carrier.val.map f.op s := by
    intro y' y f s
    change (stackFiniteLocallyFree_restrictOfTrans
        (fun z => F.pullback z ⊗ M.pullback z)
        (fun {z' z} h =>
          letI : (F.pullback z).obj.IsQuasicoherent :=
            letI : (F.pullback z).obj.IsLocallyFree := (F.pullback z).property.1
            inferInstance
          let pbTensor :
              (FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z ⊗ M.pullback z) ≅
                (FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z) ⊗
                  (FiniteLocallyFreeSheaf.pullback h.base).obj (M.pullback z) :=
            ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree z'.base)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                  (F.pullback z ⊗ M.pullback z)) ≪≫
                (Scheme.Modules.pullback h.base).mapIso
                  (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι
                    (F.pullback z) (M.pullback z)).symm ≪≫
                asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h.base)
                  (F.pullback z).obj (M.pullback z).obj) ≪≫
                MonoidalCategory.tensorIso
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base (F.pullback z)).symm)
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base (M.pullback z)).symm) ≪≫
                Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z'.base).ι
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj (F.pullback z))
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj (M.pullback z)))
          pbTensor ≪≫
            MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans F h)
              (stackFiniteLocallyFree_trans M h))
        ((Pseudofunctor.CoGrothendieck.map g).map f)) s =
      (stackFiniteLocallyFree_restrictOfTrans
        (fun z => (stackFiniteLocallyFree_pullback g F).pullback z ⊗
          (stackFiniteLocallyFree_pullback g M).pullback z)
        (fun {z' z} h =>
          letI : ((stackFiniteLocallyFree_pullback g F).pullback z).obj.IsQuasicoherent :=
            letI : ((stackFiniteLocallyFree_pullback g F).pullback z).obj.IsLocallyFree :=
              ((stackFiniteLocallyFree_pullback g F).pullback z).property.1
            inferInstance
          let pbTensor :
              (FiniteLocallyFreeSheaf.pullback h.base).obj
                  ((stackFiniteLocallyFree_pullback g F).pullback z ⊗
                    (stackFiniteLocallyFree_pullback g M).pullback z) ≅
                (FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g F).pullback z) ⊗
                  (FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g M).pullback z) :=
            ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree z'.base)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                  ((stackFiniteLocallyFree_pullback g F).pullback z ⊗
                    (stackFiniteLocallyFree_pullback g M).pullback z)) ≪≫
                (Scheme.Modules.pullback h.base).mapIso
                  (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι
                    ((stackFiniteLocallyFree_pullback g F).pullback z)
                    ((stackFiniteLocallyFree_pullback g M).pullback z)).symm ≪≫
                asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h.base)
                  ((stackFiniteLocallyFree_pullback g F).pullback z).obj
                  ((stackFiniteLocallyFree_pullback g M).pullback z).obj) ≪≫
                MonoidalCategory.tensorIso
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                    ((stackFiniteLocallyFree_pullback g F).pullback z)).symm)
                  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h.base
                    ((stackFiniteLocallyFree_pullback g M).pullback z)).symm) ≪≫
                Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree z'.base).ι
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g F).pullback z))
                  ((FiniteLocallyFreeSheaf.pullback h.base).obj
                    ((stackFiniteLocallyFree_pullback g M).pullback z)))
          pbTensor ≪≫
            MonoidalCategory.tensorIso
              (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g F) h)
              (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) h))
        f) s
    dsimp only [stackFiniteLocallyFree_restrictOfTrans]
    simp only [stackFiniteLocallyFree_trans_pullback]
    rfl
  have hpres :
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier.val ≅
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M)).carrier.val :=
    PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {X₁ X₂} φ => by
      apply ModuleCat.hom_ext
      ext s
      simp only [CategoryTheory.comp_apply, Iso.refl_hom]
      exact hmap φ.unop s)
  have hcarrier :
      (stackFiniteLocallyFree_pullback g (stackFiniteLocallyFree_tensor F M)).carrier ≅
        (stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback g F)
          (stackFiniteLocallyFree_pullback g M)).carrier :=
    { hom := ⟨hpres.hom⟩
      inv := ⟨hpres.inv⟩
      hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
      inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }
  refine ⟨⟨stackFiniteLocallyFree_toEtaleMap hcarrier.hom,
    stackFiniteLocallyFree_toEtaleMap hcarrier.inv, ?_, ?_⟩⟩
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, hcarrier.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, hcarrier.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]

/-- Pulling a realization of `F_et ⊗ L` back along a morphism of Deligne-Mumford stacks
realizes the tensor product of the pulled-back module with the pulled-back line bundle. -/
@[blueprint "qchern3_part3_f_twist_pull_comparison"]
theorem twistTopChernPullComparison
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : X.X ⟶ Y.X)
    (F E : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale E ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing Y.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj (stackFiniteLocallyFree_toEtale F))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y.X).hom).obj L))) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E) ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing X.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X.X).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X.X).hom).obj
            (rationalSectionPullbackTarget g hX.1 hY.1 L)))) := by
  let _ := hF; let _ := hE
  obtain ⟨M, -, ⟨eM⟩⟩ := (chernOperationsPart3ELineBundleFormula Y hY L).1
  obtain ⟨eFM⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1 F M
  let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  let toCommX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).hom
  let fromCommX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv
  let eE_FM : stackFiniteLocallyFree_toEtale E ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F M) :=
    e ≪≫ fromCommY.mapIso
      (TauCeti.SheafOfModules.tensorProductCongrRight
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (M := toCommY.obj (stackFiniteLocallyFree_toEtale F))
        (toCommY.mapIso eM.symm)) ≪≫
      eFM.symm
  let pbF : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor) ⥤
      SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    toCommY ⋙
      Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hY.1 hX.1) ⋙
      fromCommX
  obtain ⟨ePbE⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g hY.1 hX.1 E
  obtain ⟨ePbFM⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g hY.1 hX.1
    (stackFiniteLocallyFree_tensor F M)
  obtain ⟨ePbTensor⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso g F M
  obtain ⟨eToEtaleTensorX⟩ := stackFiniteLocallyFree_toEtale_tensor hX.1
    (stackFiniteLocallyFree_pullback g F) (stackFiniteLocallyFree_pullback g M)
  obtain ⟨ePbM⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g hY.1 hX.1 M
  let eM_L_X : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M) ≅
      rationalSectionPullbackTarget g hX.1 hY.1 L :=
    ePbM.symm ≪≫ pbF.mapIso eM
  exact ⟨ePbE.symm ≪≫ pbF.mapIso eE_FM ≪≫ ePbFM ≪≫ ePbTensor ≪≫ eToEtaleTensorX ≪≫
    fromCommX.mapIso
      (TauCeti.SheafOfModules.tensorProductCongrRight
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (M := toCommX.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g F)))
        (toCommX.mapIso eM_L_X))⟩

end HodgeAtoms.Stack
