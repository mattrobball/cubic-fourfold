module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Topology.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.qc_atlas_of_isQuasiCompact_qcqs_restrict_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Over a quasi-separated scheme, an algebraic space whose underlying point space is compact
has a smooth atlas quasi-compact over the base. -/
@[blueprint "qc_smooth_atlas_of_alg_space"]
theorem exists_qc_smooth_atlas_of_alg_space {S : Scheme.{u}} [QuasiSeparatedSpace ↥S]
    (M : Over (AlgSpace.ofScheme.obj S)) [CompactSpace (Points M.left.obj)] :
    ∃ A : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor,
      QuasiCompact ((StackOver.ofAlgSpace M).atlasStr A) := by
  classical
  -- Rebase `M` over the terminal scheme (affine, hence compact and quasi-separated)
  -- instead of over `S`, which need not be compact.
  let MT : Over (AlgSpace.ofScheme.obj (⊤_ Scheme.{u})) :=
    Over.mk (M.hom ≫ AlgSpace.ofScheme.map (terminal.from S))
  let 𝒳T : StackOver (⊤_ Scheme.{u}) := StackOver.ofAlgSpace MT
  have h𝒳 : IsAlgebraicStack 𝒳T.X := algebraicSpace_isArtinStack M.left
  obtain ⟨A0⟩ := h𝒳.nonempty_smoothAtlas
  have hPoints : @CompactSpace (dmFiniteTypeProperStacks.points 𝒳T.X)
      (dmFiniteTypeProperStacks.pointsTopology 𝒳T.X) :=
    @Homeomorph.compactSpace _ _ _
      (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)) _
      (points_atlas_and_space_agreement.1 M.left).some
  obtain ⟨A', hqcT⟩ :=
    StacksBridge.exists_qcAtlas_of_compactSpace_points_qcqs (⊤_ Scheme.{u}) 𝒳T h𝒳 A0 hPoints
  refine ⟨A', ?_⟩
  have hCompactU : CompactSpace A'.U :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ (𝒳T.atlasStr A') hqcT _
  exact @quasiCompact_of_compactSpace _ _ ((StackOver.ofAlgSpace M).atlasStr A') hCompactU _

end HodgeAtoms.Stack
