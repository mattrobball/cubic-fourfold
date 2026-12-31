module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The atlas chart over an open piece `D` of `U₀` is the chart whose structural morphism is the
scheme-stack morphism of the inclusion followed by the atlas. -/
@[blueprint "atlasOpenChart_eq_schemeStackMap"]
theorem atlasOpenChart_eq_schemeStackMap {Y : StackInGroupoids.{u}} (U₀ : Scheme.{u})
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (D : Scheme.{u}) (ι : D ⟶ U₀) (hι : IsOpenImmersion ι)
    (h : IsRepresentableWith (HoldsViaSome @Etale) ((HodgeAtoms.schemeStackMap ι).vcomp p₀)) :
    atlasOpenChart U₀ p₀ hEt₀ D ι hι =
      { V := AlgSpace.ofScheme.obj D, v := (HodgeAtoms.schemeStackMap ι).vcomp p₀, isEtale := h } := by
  revert h
  rw [HodgeAtoms.schemeStackMap_def]
  intro h
  rfl

end HodgeAtoms.Stack
