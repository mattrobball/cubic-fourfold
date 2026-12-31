module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.groupoid_grothendieck_slice_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_carrier_presheaf_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_site_topology_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- The slice of the big flat site at an object over a scheme is the big flat site of
that scheme. Its structure presheaf is the restriction of the stack's structure presheaf. -/
@[blueprint "flat_slice_ringed_scheme_site"]
theorem flatSlice_ringedSchemeSite
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : F.CoGrothendieck) :
    let p := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward U.base
    p.IsEquivalence ∧
      p.inducedTopology (Scheme.fppfTopology.over U.base.left) = site.siteTopology.over U ∧
      (Over.forget U).op ⋙ site.carrierSheaf.obj =
        p.op ⋙ (Over.forget U.base.left).op ⋙ Scheme.Γ := by
  dsimp only
  let q := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F)
  let : q.IsEquivalence := groupoidGrothendieckSlice_isEquivalence F U
  refine ⟨(q.asEquivalence.trans (Over.iteratedSliceEquiv U.base)).isEquivalence_functor, ?_, ?_⟩
  · exact flatSlice_siteTopology_compatibility F site U
  · exact flatSlice_carrierPresheaf_restriction F site U

end HodgeAtoms.Stack
