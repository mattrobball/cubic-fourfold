module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduction_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_adjoint
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1 smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- Evaluate a comparison between two derived pullbacks on the coinduced model. -/
theorem actionCoinductionAdjoint
    {U V : Type u} [SmallCategory.{u} U] [SmallCategory.{u} V]
    {I : GrothendieckTopology U} {L : GrothendieckTopology V}
    {R : Sheaf I CommRingCat.{u}} {S : Sheaf L CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (φ ψ : RingedToposMorphism R S) [(moduleDirectImage φ).Additive]
    (D : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    {K : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))}
    (e : DerivedCategory.Q.obj D ≅ K)
    (k : (ringedToposTotalLeftPullback R S φ).obj K ⟶ (ringedToposTotalLeftPullback R S ψ).obj K) :
    letI := (modulePullback_preserves_kflat_and_quasi_iso R S ψ).choose
    let C := ((modulePullback R S ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj D
    let J := ((moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let F := ringedToposTotalLeftPullback R S φ
    let G := ringedToposTotalLeftPullback R S ψ
    (∀ ρ : (moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ unboundedTotalDirectImage φ,
      (∀ E : CochainComplex (SheafOfModules.{u} (ringCatSheaf S)) ℤ, E.IsKInjective →
        IsIso (ρ.app E)) → IsIso (ρ.app C)) →
    ∃ h : K ⟶ DerivedCategory.Q.obj J,
      F.map h ≫ coinductionCochainEvaluation φ C =
        k ≫ G.map e.inv ≫ (ringedToposPullbackCochainComparison R S ψ).app D := by
  intro C J F G hc
  exact affineCochainAdjoint φ C hc K
    (k ≫ G.map e.inv ≫ (ringedToposPullbackCochainComparison R S ψ).app D)

end HodgeAtoms
