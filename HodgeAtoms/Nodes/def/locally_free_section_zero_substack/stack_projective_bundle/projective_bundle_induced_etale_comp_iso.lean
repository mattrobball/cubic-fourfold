module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The module pullback along the induced étale ringed-topos morphism of a composite
scheme morphism, identified with the composite of the module pullbacks along the
induced étale ringed-topos morphisms of the factors: transport along
`schemeStackMap_comp_eq`, then the composition comparison of induced étale ringed
topoi, then the module-pullback composition comparison. -/
@[blueprint "projective_bundle_induced_etale_comp_iso"]
def projectiveBundleInducedEtaleCompIso {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) ≅
      Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap g)
            (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) ⋙
        Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) :=
  eqToIso (by rw [schemeStackMap_comp_eq]) ≪≫
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
        (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
        (schemeStack_isDeligneMumford T₀)) ≪≫
    Sheaf.modulePullbackCompIso.{u + 1} _ _

end HodgeAtoms.Stack
