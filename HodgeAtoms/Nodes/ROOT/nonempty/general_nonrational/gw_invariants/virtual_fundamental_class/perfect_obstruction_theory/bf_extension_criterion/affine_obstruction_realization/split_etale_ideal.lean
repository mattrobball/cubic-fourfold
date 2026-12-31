module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.comparison_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.iso_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.structure_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale ideal of the split square-zero thickening of an affine scheme by a
module `J` is the sheaf associated to `J`. -/
@[blueprint "split_square_zero_etale_ideal"]
theorem comparisonIdeal_splitSquareZero_iso
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J] :
    Nonempty (comparisonIdeal
        (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
        ((etaleAssociatedModuleFunctor R U eU).obj J)) := by
  obtain ⟨hqc, z, zs⟩ := splitEtale_comparisonIdeal_sections R U eU J
  have hU : IsAffine U := IsAffine.of_isIso eU.hom
  let X := (schemeStack U).toSchPseudofunctor
  let gen := structureSheafComparison_gen X
  let T := schemeEtaleObj U (𝟙 U)
  have hT : IsTerminal T := schemeEtaleObjIdentityIsTerminal U
  let G := comparisonIdeal
    (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom))
  let K := (SheafOfModules.restrictScalars gen.inv).obj G
  have hK : K.IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso gen.symm hqc
  let φ := ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv |>.trans
      (schemeEtaleRingEquiv U (𝟙 U)) |>.trans
      (((sheafToPresheaf _ _).mapIso gen).app (op T)).ringCatIsoToRingEquiv
  have cmp : Nonempty ((ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom ⋙
      associatedSheafFunctor (structureSheaf X) hT) ≅ etaleAssociatedModuleFunctor R U eU) :=
    HodgeAtoms.etaleAssociatedModule_terminal_iso R U eU hT
  obtain ⟨cmp⟩ := cmp
  let J' : ModuleCat.{u + 1} R := ModuleCat.of R (ULift.{u + 1} J)
  obtain ⟨res⟩ := etaleAssociatedModuleFunctor_obj_iso_of_linearEquiv R U eU J' J
    ULift.moduleEquiv
  let M := (ModuleCat.restrictScalars.{u + 1} φ.symm.toRingHom).obj J'
  -- scalars on `G(T)` read through the comparison
  have key : ∀ s : (structureSheaf X).obj.obj (op T),
      (gen.inv.hom.app (op T)) s =
        schemeEtaleRingEquiv U (𝟙 U)
          (eU.hom.appTop.hom ((Scheme.ΓSpecIso R).inv.hom (φ.symm s))) := by
    intro s
    have h : (gen.hom.hom.app (op T)) (schemeEtaleRingEquiv U (𝟙 U)
        (eU.hom.appTop.hom ((Scheme.ΓSpecIso R).inv.hom (φ.symm s)))) = s :=
      φ.apply_symm_apply s
    refine (congrArg (gen.inv.hom.app (op T)) h.symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op T)) gen.hom_inv_id) _
  let za : M ≃+ G.val.obj (op T) :=
    (show M ≃+ J from (AddEquiv.ulift : ULift.{u + 1} J ≃+ J)).trans z
  have iz : M ≅ (SheafOfModules.evaluation (structureSheaf X) (op T)).obj K :=
    LinearEquiv.toModuleIso
      (show M ≃ₗ[(structureSheaf X).obj.obj (op T)]
          (SheafOfModules.evaluation (structureSheaf X) (op T)).obj K from
        { toFun := za
          invFun := za.symm
          left_inv := za.symm_apply_apply
          right_inv := za.apply_symm_apply
          map_add' := za.map_add
          map_smul' := fun s m => by
            change z (φ.symm s • (show ULift.{u + 1} J from m).down) =
              (show (structureSheafCommRing X).obj.obj (op T) from (gen.inv.hom.app (op T)) s) •
                z (show ULift.{u + 1} J from m).down
            rw [zs, key] })
  obtain ⟨hA⟩ := splitEtale_iso_associatedSheaf U hU hT K hK M iz
  have eK : K ≅ (etaleAssociatedModuleFunctor R U eU).obj J := hA ≪≫ cmp.app J' ≪≫ res
  have hgen : gen.hom = (structureSheafComparison (schemeStack U)).hom :=
    splitEtale_structureSheafComparison_eq (schemeStack U) (schemeStack_isDeligneMumford U)
  rw [← hgen]
  exact ⟨((sheafRestrictEquiv gen).counitIso.app G).symm ≪≫
    (SheafOfModules.restrictScalars gen.hom).mapIso eK⟩

end HodgeAtoms.Stack
