module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Stack

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The family of marked maps carried by each object of a stable-map stack over a test scheme. -/
abbrev stableMapFamily (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    Pseudofunctor.CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor ⥤
      Fam(Y.structureMap,n) :=
  letI := degreeStableMapProperty_isClosed Y n β
  sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory ⋙
    Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι

end HodgeAtoms
