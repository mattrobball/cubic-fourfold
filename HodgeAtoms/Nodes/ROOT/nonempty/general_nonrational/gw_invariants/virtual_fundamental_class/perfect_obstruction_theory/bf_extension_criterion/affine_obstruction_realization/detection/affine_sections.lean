module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.structure_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.associated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.direct_sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

/-- An affine direct image is the associated module of the source sections,
viewed as a module over the target. -/
theorem affineDirectImage_iso_of_sections {T U : Scheme.{u}} (f : T ⟶ U) [IsAffineHom f]
    (R : CommRingCat.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (N : SheafOfModules.{u + 1} (O(T))) (hN : N.IsQuasicoherent)
    (M : ModuleCat.{u} R) (z : M ≃+ N.val.obj (op (I(T))))
    (hz : ∀ (r : R) (m : M), z (r • m) =
      (show (O(T)).obj.obj (op (I(T))) from schemeEtaleRingEquiv T (𝟙 T)
        (f.appTop (((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv r))) •
          z m) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
      ((etaleAssociatedModuleFunctor R U eU).obj M) ≅
        (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (D(U)) (D(T)))).obj N) := by
  let G := (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (D(U)) (D(T)))).obj N
  have hG : G.IsQuasicoherent := affine_moduleDirectImage_isQuasicoherent
    (schemeStackMap f) (D(U)) (D(T)) (schemeStackMap_affineOverTest f) N hN
  obtain ⟨a, ha⟩ := schemeDirectImage_terminal_sections f N
  obtain ⟨θ⟩ := etaleAssociatedModule_terminal_iso_uliftFunctor R U eU
  rw [← splitEtale_structureSheafComparison_eq (schemeStack U) (D(U))]
  suffices hz' : ∀ (r : R) (m : M), a.symm (z (r • m)) =
      (show (O(U)).obj.obj (op (I(U))) from schemeEtaleRingEquiv U (𝟙 U)
        (((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv r)) •
          a.symm (z m) by
    obtain ⟨e, -⟩ := etaleAssociatedModule_iso_of_terminal_sections R U eU G hG M
      (z.trans a.symm) hz' θ
    exact ⟨e.symm⟩
  intro r m
  apply a.injective
  rw [a.apply_symm_apply, hz]
  exact ((ha (((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso eU.op).commRingCatIsoToRingEquiv r)
    (a.symm (z m))).trans (by rw [a.apply_symm_apply])).symm

end HodgeAtoms.Stack
