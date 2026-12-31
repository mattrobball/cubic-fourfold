module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace HodgeAtoms.EquivariantLoop

/-- The zero-dimensional complex chart structure on the point. -/
abbrev pointChartedSpace : ChartedSpace (Fin 0 → ℂ) PUnit.{1} :=
  (Homeomorph.homeomorphOfUnique PUnit.{1} (Fin 0 → ℂ)).isOpenEmbedding.singletonChartedSpace

/-- The finite Borel approximations of the point, the complex projective spaces, are compact
complex manifolds with holomorphic homogeneous-coordinate trivializations. -/
@[blueprint "point_borel_stage_complex_manifolds"]
theorem pointBorelStageComplexManifolds :
    letI := pointChartedSpace
    BorelStageComplexManifolds PUnit.{1} 0 := by
  let := pointChartedSpace
  have : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω PUnit.{1} :=
    (Homeomorph.homeomorphOfUnique PUnit.{1} (Fin 0 → ℂ)).isOpenEmbedding.isManifold_singleton
  refine finiteBorelAtlasOfHolomorphicAction PUnit.{1} 0 ?_
  exact (contMDiffOn_const (c := PUnit.unit)).congr fun _ _ => rfl

end HodgeAtoms.EquivariantLoop
