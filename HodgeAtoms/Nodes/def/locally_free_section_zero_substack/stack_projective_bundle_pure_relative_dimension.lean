module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_base_change_etale_surjective_atlas
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_etale_atlas_pure_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For any scheme `S`, Deligne–Mumford stack `Y` over `S`, positive rank `r ≥ 1`, and finite
locally free `𝒪_Y`-module `F` of constant rank `r`, the projective bundle projection
`p : P_Y(F) → Y` has pure relative dimension `r - 1`. -/
@[blueprint "stack_projective_bundle_pure_relative_dimension"]
theorem stackProjectiveBundle_isPureRelativeDimension
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hr : 1 ≤ r) (hF : EtaleModuleHasRank F r) :
    IsPureRelativeDimensionDMStacks (stackProjectiveBundleProj Y hY F hF).left (r - 1) := by
  intro T t
  -- The scheme base change is the projective bundle of the dual test module.
  obtain ⟨R, e, hbase⟩ := stackProjectiveBundle_chart (Y := Y) hY F hF t
  constructor
  · -- The chart equivalence is an étale surjective scheme atlas of the fibre product.
    exact stackProjectiveBundle_baseChange_hasEtaleSurjectiveAtlas hY F hF T t
  · intro U p hEtale hSurj
    -- Every such atlas, followed by the second projection, is étale over the scheme
    -- projective-bundle projection, hence of pure relative dimension `r - 1`.
    exact stackProjectiveBundle_etaleAtlas_hasPureRelativeDimension
      hY F hr hF T t U p hEtale hSurj

end HodgeAtoms.Stack
