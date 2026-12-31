module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The total functor of the chosen atlas corresponds to the marked unit
on slice total categories. -/
theorem atlasMap_totalComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let j := (stackActionQuotient_unit_marked_exists G X A).choose
    Nonempty (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G X A).left ⋙
        sliceExtensionTotalComparison P.1 ≅
      sliceExtensionTotalComparison X.val ⋙ Pseudofunctor.CoGrothendieck.map j) := by
  intro P j
  have hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  unfold stackActionQuotientAtlasMap
  exact ⟨(StackOver.ofSlice_map_exists X.property.1 hP.1 X.property.2 hP.2 j).choose_spec.choose⟩

end HodgeAtoms.Stack
