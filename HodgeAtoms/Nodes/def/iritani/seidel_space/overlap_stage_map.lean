module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The stage-`m` map from the overlap model to the zero-chart model. -/
@[blueprint "seidel_stage_overlap_chart_zero_map"]
def seidelStageOverlapChartZeroMap (m : ℕ) :
    torusBorelApproximation Bool (SeidelOverlap k Y) m ⟶
      torusBorelApproximation Bool ↥(seidelChartZero k Y) m :=
  torusBorelDescend (MonoidHom.id _) (ContinuousMap.id _) (fun t v => by simp)
    ⟨fun x => ⟨x.1, x.2.1⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
    (fun t x => Subtype.ext ((seidelOverlap_smul_val k Y t x).trans
      (seidelChartZero_smul_val k Y t ⟨x.1, x.2.1⟩).symm))

/-- The overlap stage map to the zero chart at a represented point. -/
@[blueprint "seidel_stage_overlap_chart_zero_map_mk"]
theorem seidelStageOverlapChartZeroMap_mk (m : ℕ) (v : TorusVectors Bool m)
    (x : SeidelOverlap k Y) :
    (seidelStageOverlapChartZeroMap k Y m).hom (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) v ⟨x.1, x.2.1⟩ :=
  torusBorelDescend_mk (MonoidHom.id _) (ContinuousMap.id _) (fun t v => by simp)
    (⟨fun x => ⟨x.1, x.2.1⟩, Continuous.subtype_mk continuous_subtypeVal _⟩ :
      C(SeidelOverlap k Y, ↥(seidelChartZero k Y)))
    (fun t x => Subtype.ext ((seidelOverlap_smul_val k Y t x).trans
      (seidelChartZero_smul_val k Y t ⟨x.1, x.2.1⟩).symm)) v x

end HodgeAtoms
