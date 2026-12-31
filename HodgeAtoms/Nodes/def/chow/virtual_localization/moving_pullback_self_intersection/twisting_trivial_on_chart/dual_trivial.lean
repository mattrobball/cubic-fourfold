module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_to_etale_dual_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectnessAlongADenseSubsite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Pullbacks of dual line bundles which are trivial

If a line bundle on a stack becomes trivial on a substack, then so does its dual, on the small étale site
of every stack over the substack.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- The pullback of the unit module along a morphism of stacks is the unit module. -/
private theorem pullback_unit_carrierIso {W X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom W X) :
    Nonempty ((stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_unit X)).carrier ≅
      (stackFiniteLocallyFree_unit W).carrier) :=
  ⟨(SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {y' y} g => by ext s; rfl))⟩

/-- On the small étale site of a Deligne–Mumford stack, the dual of the unit module is the unit. -/
private theorem dual_unit_toEtale_iso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_unit Y)) ≅ SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor)) := by
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_toEtale_dual_iso hY (stackFiniteLocallyFree_unit Y)
    (stackFiniteLocallyFree_unit_rank Y)
  obtain ⟨eU⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := Y)
  let R := structureSheaf Y.toSchPseudofunctor
  let Rc := structureSheafCommRing Y.toSchPseudofunctor
  let e := structureSheafComparison Y
  let toComm := SheafOfModules.restrictScalars.{u + 1} e.hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} e.inv
  let Uc : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf Rc) := SheafOfModules.unit _
  have h₁ : toComm.obj (SheafOfModules.unit R) ≅ Uc :=
    Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso e
  have h₂ : fromComm.obj Uc ≅ SheafOfModules.unit R :=
    Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso e.symm
  have h₃ : toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y)) ≅ Uc :=
    toComm.mapIso eU ≪≫ h₁
  have : TauCeti.SheafOfModules.IsInvertible.{u + 1}
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y)) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hY
      (stackFiniteLocallyFree_unit Y) 1 (stackFiniteLocallyFree_unit_rank Y))
  have : TauCeti.SheafOfModules.IsInvertible (R := R) (SheafOfModules.unit R) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso eU
  have : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf Rc)
      (toComm.obj (SheafOfModules.unit R)) := isInvertible_restrictScalars_of_isIso e.hom _
  have : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf Rc) Uc :=
    TauCeti.SheafOfModules.IsInvertible.of_iso h₁
  have : IsIso ((ihom.ev Uc).app Uc) := SheafOfModules.isIso_evaluation_dual_of_isInvertible Uc
  have h₄ : SheafOfModules.dual.{u + 1} Uc ≅ Uc :=
    (λ_ (SheafOfModules.dual.{u + 1} Uc)).symm ≪≫ asIso ((ihom.ev Uc).app Uc)
  exact ⟨e₁ ≪≫ fromComm.mapIso (SheafOfModules.dualIso.{u + 1} h₃ ≪≫ h₄) ≪≫ h₂⟩

/-- Let `L` be a module on `P` with a map to the pullback of the unit module along `p : P ⟶ X`, which
becomes an isomorphism on `ι : U ⟶ P`. Then the pullback of the dual of `L` along a composite `γ ≫ ι` is
trivial on the small étale site. -/
theorem stackFiniteLocallyFree_pullback_dual_toEtale_iso_unit {V U P X : StackInGroupoids.{u}}
    (hV : IsDeligneMumford V) (γ : StackInGroupoids.Hom V U) (ι : StackInGroupoids.Hom U P)
    (p : StackInGroupoids.Hom P X) (L : StackFiniteLocallyFreeModule P)
    (α : L.carrier ⟶ (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_unit X)).carrier)
    (hα : IsIso (stackFiniteLocallyFree_pullbackMap ι α)) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (γ.vcomp ι)
      (stackFiniteLocallyFree_dual L)) ≅ SheafOfModules.unit (structureSheaf V.toSchPseudofunctor)) := by
  obtain ⟨up⟩ := pullback_unit_carrierIso p
  obtain ⟨uι⟩ := pullback_unit_carrierIso ι
  obtain ⟨uγ⟩ := pullback_unit_carrierIso γ
  let eU : (stackFiniteLocallyFree_pullback ι L).carrier ≅ (stackFiniteLocallyFree_unit U).carrier :=
    asIso (stackFiniteLocallyFree_pullbackMap ι α) ≪≫
      HodgeAtoms.stackFiniteLocallyFree_pullbackCarrierIsoAux ι up ≪≫ uι
  let eV : (stackFiniteLocallyFree_pullback (γ.vcomp ι) L).carrier ≅
      (stackFiniteLocallyFree_unit V).carrier :=
    (stackFiniteLocallyFree_pullbackCompIso γ ι L).symm ≪≫
      HodgeAtoms.stackFiniteLocallyFree_pullbackCarrierIsoAux γ eU ≪≫ uγ
  obtain ⟨e₁⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso (γ.vcomp ι) L
  obtain ⟨e₂⟩ := stackFiniteLocallyFree_dual_toEtale_of_carrier_iso eV
  obtain ⟨e₃⟩ := dual_unit_toEtale_iso hV
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

end HodgeAtoms.Stack
