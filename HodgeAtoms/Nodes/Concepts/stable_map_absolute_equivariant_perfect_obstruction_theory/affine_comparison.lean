module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.finite_comparison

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

/-- Affine direct image of a finite complex of quasi-coherent modules
is computed by termwise direct image. -/
theorem affine_directImageCochainComparison {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    [(moduleDirectImage Φ(f, hY, hP)).Additive]
    (rho : (moduleDirectImage Φ(f, hY, hP)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ unboundedTotalDirectImage Φ(f, hY, hP))
    (hrho : ∀ I : CochainComplex (SheafOfModules.{u + 1} (O(P))) ℤ, I.IsKInjective →
      IsIso (rho.app I))
    (K : CochainComplex (SheafOfModules.{u + 1} (O(P))) ℤ)
    (hK : ∀ i, (K.X i).IsQuasicoherent)
    (hb : {i : ℤ | ¬ IsZero (K.X i)}.Finite) :
    IsIso (rho.app K) := by
  obtain ⟨_, hd, _⟩ := unboundedTotalDirectImage_isTriangulated Φ(f, hY, hP)
  let F := (moduleDirectImage Φ(f, hY, hP)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  let W := HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (O(P))) (ComplexShape.up ℤ)
  letI cs : (unboundedTotalDirectImage Φ(f, hY, hP)).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift (F.totalRightDerived DerivedCategory.Q W)
      (F.totalRightDerivedUnit DerivedCategory.Q W) W ℤ
  have ht := unboundedTotalDirectImage_isTriangulatedAux Φ(f, hY, hP)
  refine @HodgeAtoms.isIso_directImageCochainUnit_of_finite _ _ _ _ _ _ _ _
    (moduleDirectImage Φ(f, hY, hP)) _ (unboundedTotalDirectImage Φ(f, hY, hP)) cs ht rho
    (fun M => M.IsQuasicoherent) ?_ K hK hb
  intro i M hM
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
  exact HodgeAtoms.isIso_directImageCochainUnit_single Φ(f, hY, hP) rho hrho M hv i

end HodgeAtoms.Stack
