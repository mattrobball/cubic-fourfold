module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For composable scheme morphisms `f` and `g`, the comparison
`projectiveBundleInducedEtaleCompIso f g` supplied by
`projective_bundle_induced_etale_comp_iso` equals, as a natural isomorphism, the
composite of transport along `schemeStackMap_comp_eq`, then
`Sheaf.modulePullbackTwoIso` applied to `etaleRingedToposCompositionIso` of the
scheme-stack maps, then `Sheaf.modulePullbackCompIso`. -/
theorem projectiveBundleInducedEtaleCompIso_def {T₀ T₁ T₂ : Scheme.{u}} (f : T₀ ⟶ T₁)
    (g : T₁ ⟶ T₂) :
    projectiveBundleInducedEtaleCompIso f g =
      eqToIso (by rw [schemeStackMap_comp_eq]) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1}
          (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
            (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
            (schemeStack_isDeligneMumford T₀)) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} _ _ := by
  rfl

end HodgeAtoms.Stack
