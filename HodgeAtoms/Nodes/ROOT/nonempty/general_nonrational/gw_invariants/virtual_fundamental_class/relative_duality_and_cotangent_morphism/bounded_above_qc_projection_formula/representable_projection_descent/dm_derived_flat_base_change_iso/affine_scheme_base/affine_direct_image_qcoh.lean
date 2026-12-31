module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc

/-!
# Direct images of quasi-coherent modules along affine representable morphisms
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1 smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- The direct image of a quasi-coherent module along a morphism of Deligne--Mumford stacks
which is represented by affine schemes is quasi-coherent. -/
theorem affine_moduleDirectImage_isQuasicoherent {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (M : SheafOfModules.{u + 1} (O(P))) (hM : M.IsQuasicoherent) :
    ((moduleDirectImage Φ(f, hY, hP)).obj M).IsQuasicoherent := by
  have hadd := (modulePullback_moduleDirectImage_additive f hY hP).2
  obtain ⟨rho, _, hrhoK⟩ := exists_directImageCochainUnit Φ(f, hY, hP)
  have hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Y))) j).obj
        ((unboundedTotalDirectImage Φ(f, hY, hP)).obj
          ((DerivedCategory.singleFunctor _ 0).obj M))) := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · have : ((unboundedTotalDirectImage Φ(f, hY, hP)).obj
          ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE 0 :=
        isGE_unboundedTotalDirectImage_obj _ _ 0
      exact DerivedCategory.isZero_of_isGE _ 0 j hj
    · exact affine_directImage_single_isZero f hY hP hf M hM j hj
  have h := HodgeAtoms.isIso_directImageCochainUnit_single Φ(f, hY, hP) rho hrhoK M hv 0
  let K : CochainComplex (SheafOfModules.{u + 1} (O(P))) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M
  let N := (moduleDirectImage Φ(f, hY, hP)).obj M
  have e₁ : (unboundedTotalDirectImage Φ(f, hY, hP)).obj
      ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (unboundedTotalDirectImage Φ(f, hY, hP)).obj (DerivedCategory.Q.obj K) :=
    (unboundedTotalDirectImage Φ(f, hY, hP)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)
  have e₂ : (unboundedTotalDirectImage Φ(f, hY, hP)).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((moduleDirectImage Φ(f, hY, hP)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) := (asIso (rho.app K)).symm
  have e₃ : DerivedCategory.Q.obj (((moduleDirectImage Φ(f, hY, hP)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N) :=
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (moduleDirectImage Φ(f, hY, hP)) (ComplexShape.up ℤ) 0).app M)
  have e := e₁ ≪≫ e₂ ≪≫ e₃
  have hsingle : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(P))) j).obj
      ((DerivedCategory.singleFunctor _ 0).obj M)).IsQuasicoherent := by
    intro j
    by_cases hj : j = 0
    · subst hj
      exact (SheafOfModules.isQuasicoherent (O(P))).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
    · refine isQuasicoherent_of_zero_object (R := O(P)) _ ?_
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ 0).obj M) 0 j hj
      · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj M) 0 j hj
  have h0 := dmDirectImage_homology_isQuasicoherent f hP hY (affineRepresentable_qcSeparated f hf)
    (affineRepresentable_scheme f hf) _ hsingle 0
  exact (SheafOfModules.isQuasicoherent (O(Y))).prop_of_iso
    ((DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 N) h0

end HodgeAtoms.Stack
