module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square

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

/-- For a complex computing its derived direct image the adjoint map into the
termwise pushforward evaluates under the ordinary cochain counit. -/
theorem affineCochainAdjoint
    {U V : Type u} [SmallCategory.{u} U] [SmallCategory.{u} V]
    {I : GrothendieckTopology U} {L : GrothendieckTopology V}
    {R : Sheaf I CommRingCat.{u}} {S : Sheaf L CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) [(moduleDirectImage φ).Additive]
    (C : CochainComplex (SheafOfModules.{u} (ringCatSheaf S)) ℤ)
    (hc : ∀ ρ : (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ unboundedTotalDirectImage φ,
      (∀ E : CochainComplex (SheafOfModules.{u} (ringCatSheaf S)) ℤ, E.IsKInjective →
        IsIso (ρ.app E)) → IsIso (ρ.app C))
    (K : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
    letI := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let J := ((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let F := ringedToposTotalLeftPullback R S φ
    ∀ k : F.obj K ⟶ DerivedCategory.Q.obj C, ∃ h : K ⟶ DerivedCategory.Q.obj J,
      F.map h ≫ (ringedToposPullbackCochainComparison R S φ).app J ≫
        DerivedCategory.Q.map (((modulePullbackDirectImageAdjunction R S φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).counit.app C) = k := by
  intro J F k
  obtain ⟨ρ, hρ, hI⟩ := exists_directImageCochainUnit φ
  have hi := hc ρ hI
  let adj := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
  refine ⟨adj.homEquiv K (DerivedCategory.Q.obj C) k ≫ inv (ρ.app C), ?_⟩
  refine (congrArg (F.map _ ≫ ·) (hρ C).symm).trans ?_
  rw [← Category.assoc, ← F.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (adj.homEquiv K (DerivedCategory.Q.obj C)).symm_apply_apply k

end HodgeAtoms.Stack
