module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_iso
import HodgeAtoms.Nodes.«def».iritani.seidel_space.agreement
import HodgeAtoms.Nodes.«def».iritani.seidel_space.cover_glue
import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap_maps
import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap_stage_map
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The inclusion of the overlap into the zero chart is equivariant. -/
private theorem seidelOverlapChartZeroInclMap_smul (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    seidelOverlapChartZeroInclMap k Y (t • x) = t • seidelOverlapChartZeroInclMap k Y x :=
  Subtype.ext (by simp only [seidelOverlapChartZeroInclMap_apply, seidelChartZero_smul_val,
    seidelOverlap_smul_val])

/-- The inclusion of the overlap into the infinity chart is equivariant. -/
private theorem seidelOverlapChartInfinityInclMap_smul (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    seidelOverlapChartInfinityInclMap k Y (t • x) =
      t • seidelOverlapChartInfinityInclMap k Y x :=
  Subtype.ext (by simp only [seidelOverlapChartInfinityInclMap_apply,
    seidelChartInfinity_smul_val, seidelOverlap_smul_val])

/-- The overlap stage map to the zero chart is the map induced by the inclusion. -/
private theorem seidelStageOverlapChartZeroMap_eq_descend (m : ℕ) :
    seidelStageOverlapChartZeroMap k Y m =
      torusBorelDescend (n := m) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _)
        (fun _ _ => rfl) (seidelOverlapChartZeroInclMap k Y)
        (seidelOverlapChartZeroInclMap_smul k Y) := by
  refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
  induction p using TauCeti.BalancedProduct.ind with
  | h v x =>
    refine (seidelStageOverlapChartZeroMap_mk k Y m v x).trans (Eq.trans ?_
      (torusBorelDescend_mk (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl)
        (seidelOverlapChartZeroInclMap k Y) (seidelOverlapChartZeroInclMap_smul k Y) v x).symm)
    rw [seidelOverlapChartZeroInclMap_apply]
    rfl

/-- Two torus Borel classes on the two charts of the Seidel space that agree on the overlap come
from exactly one class. -/
private theorem seidelCharts_existsUnique [ContinuousSMul (Bool → ℂˣ) (SeidelSpace k Y)]
    (α : torusBorelCohomology Bool ↥(seidelChartZero k Y))
    (β : torusBorelCohomology Bool ↥(seidelChartInfinity k Y))
    (hagree : torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
        (seidelOverlapChartZeroInclMap k Y) (seidelOverlapChartZeroInclMap_smul k Y) α =
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
        (seidelOverlapChartInfinityInclMap k Y) (seidelOverlapChartInfinityInclMap_smul k Y) β) :
    ∃! c : torusBorelCohomology Bool (SeidelSpace k Y),
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartZero k Y), SeidelSpace k Y))
          (fun t e => seidelChartZero_smul_val k Y t e) c = α ∧
        torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartInfinity k Y), SeidelSpace k Y))
          (fun t e => seidelChartInfinity_smul_val k Y t e) c = β := by
  refine torusBorelCohomology_existsUnique_of_cover
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartZero k Y), SeidelSpace k Y))
    (fun t e => seidelChartZero_smul_val k Y t e)
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartInfinity k Y), SeidelSpace k Y))
    (fun t e => seidelChartInfinity_smul_val k Y t e)
    (seidelOverlapChartZeroInclMap k Y) (seidelOverlapChartZeroInclMap_smul k Y)
    (seidelOverlapChartInfinityInclMap k Y) (seidelOverlapChartInfinityInclMap_smul k Y)
    (seidelChartZero_open k Y).isOpenEmbedding_subtypeVal
    (seidelChartInfinity_open k Y).isOpenEmbedding_subtypeVal ?_ ?_ ?_ ?_ ?_ α β hagree
  · refine Topology.IsOpenEmbedding.of_comp _
      (seidelChartZero_open k Y).isOpenEmbedding_subtypeVal ?_
    have h : (Subtype.val : ↥(seidelChartZero k Y) → SeidelSpace k Y) ∘
        ⇑(seidelOverlapChartZeroInclMap k Y) = Subtype.val := by
      funext x
      rw [Function.comp_apply, seidelOverlapChartZeroInclMap_apply]
    rw [h]
    exact ((seidelChartZero_open k Y).inter
      (seidelChartInfinity_open k Y)).isOpenEmbedding_subtypeVal
  · intro w
    change (seidelOverlapChartZeroInclMap k Y w).1 = (seidelOverlapChartInfinityInclMap k Y w).1
    rw [seidelOverlapChartZeroInclMap_apply, seidelOverlapChartInfinityInclMap_apply]
  · intro x
    have hx : x ∈ seidelChartZero k Y ∪ seidelChartInfinity k Y := by
      rw [seidelChartZero_union k Y]
      exact Set.mem_univ x
    exact hx.elim (fun h => Or.inl ⟨⟨x, h⟩, rfl⟩) (fun h => Or.inr ⟨⟨x, h⟩, rfl⟩)
  · intro u v huv
    have huv' : u.1 = v.1 := huv
    refine ⟨⟨u.1, u.2, huv' ▸ v.2⟩, ?_⟩
    rw [seidelOverlapChartZeroInclMap_apply]
  · intro m j hj w
    obtain ⟨u, hu⟩ := seidelStageOverlap_surjective k Y m j hj w
    rw [seidelStageOverlapChartZeroMap_eq_descend] at hu
    exact ⟨u, hu⟩

/-- The pair of restrictions of a class of the Seidel space to the two fibres consists of a class
`a` on the fibre over `[1,0]` and the transport of `a` plus a multiple of the loop parameter
`z` by a class `e`; every such pair comes from exactly one class. -/
@[blueprint "seidel_restriction_pair_exists_unique"]
theorem seidelRestrictionPair_existsUnique (a e : SeidelFibreCohomology 0 Y) :
    ∃! c : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictZero k Y c = a ∧
        seidelRestrictInfinity k Y c =
          seidelTransport k Y (a + seidelFibreLoopParameter 0 Y * e) := by
  have : ContinuousSMul (Bool → ℂˣ) (SeidelSpace k Y) := seidelSpaceAction_continuousSMul k Y
  have key := seidelCharts_existsUnique k Y (seidelChartProjZeroPullback k Y a)
    (seidelChartProjInfinityPullback k Y
      (seidelTransport k Y (a + seidelFibreLoopParameter 0 Y * e)))
    (seidelOverlapAgreement k Y a e)
  rw [← seidelChartZeroInclusionPullback_eq k Y, ← seidelChartInfinityInclusionPullback_eq k Y]
    at key
  refine (existsUnique_congr fun c => and_congr ⟨fun h => ?_, fun h => ?_⟩
    ⟨fun h => ?_, fun h => ?_⟩).1 key
  · rw [seidelRestrictZero_chart, AlgHom.comp_apply, h, seidelChartZeroPullback_projZero]
  · rw [← h, seidelRestrictZero_chart, AlgHom.comp_apply, seidelChartProjZeroPullback_zero]
  · rw [seidelRestrictInfinity_chart, AlgHom.comp_apply, h, seidelChartInfinityPullback_projInfinity]
  · rw [← h, seidelRestrictInfinity_chart, AlgHom.comp_apply,
      seidelChartProjInfinityPullback_infinity]

end HodgeAtoms
