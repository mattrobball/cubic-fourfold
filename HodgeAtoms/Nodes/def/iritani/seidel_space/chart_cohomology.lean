module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity.api

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The fibre over `[1,0]` lands in the zero chart. -/
@[blueprint "seidel_fibre_zero_mem_chart_zero"]
theorem seidelFibreZero_mem_chartZero (y : Y) :
    seidelFibreZero k Y y ∈ seidelChartZero k Y := by
  rw [seidelFibreZero_apply]
  exact (seidelChartZero_mk_iff k Y).mpr (by rw [seidelZeroVector_val_zero]; exact one_ne_zero)

/-- The inclusion of the fibre over `[1,0]` into the zero chart. -/
@[blueprint "seidel_fibre_zero_chart"]
def seidelFibreZeroChart : C(Y, ↥(seidelChartZero k Y)) where
  toFun y := ⟨seidelFibreZero k Y y, seidelFibreZero_mem_chartZero k Y y⟩
  continuous_toFun := Continuous.subtype_mk (map_continuous (seidelFibreZero k Y)) _

/-- The fibre over `[0,1]` lands in the infinity chart. -/
@[blueprint "seidel_fibre_infinity_mem_chart_infinity"]
theorem seidelFibreInfinity_mem_chartInfinity (y : Y) :
    seidelFibreInfinity k Y y ∈ seidelChartInfinity k Y := by
  rw [seidelFibreInfinity_apply]
  exact (seidelChartInfinity_mk_iff k Y).mpr (by
    rw [seidelInfinityVector_val_one]; exact one_ne_zero)

/-- The inclusion of the fibre over `[0,1]` into the infinity chart. -/
@[blueprint "seidel_fibre_infinity_chart"]
def seidelFibreInfinityChart : C(Y, ↥(seidelChartInfinity k Y)) where
  toFun y := ⟨seidelFibreInfinity k Y y, seidelFibreInfinity_mem_chartInfinity k Y y⟩
  continuous_toFun := Continuous.subtype_mk (map_continuous (seidelFibreInfinity k Y)) _

/-- The projection of the zero chart to `Y` as a continuous map. -/
@[blueprint "seidel_chart_proj_zero_map"]
def seidelChartProjZeroMap : C(↥(seidelChartZero k Y), Y) :=
  ⟨seidelChartProjZero k Y, seidelChartProjZero_continuous k Y⟩

/-- The projection of the infinity chart to `Y` as a continuous map. -/
@[blueprint "seidel_chart_proj_infinity_map"]
def seidelChartProjInfinityMap : C(↥(seidelChartInfinity k Y), Y) :=
  ⟨seidelChartProjInfinity k Y, seidelChartProjInfinity_continuous k Y⟩

/-- The projection of the zero chart sends the fibre over `[1,0]` identically to `Y`. -/
@[blueprint "seidel_chart_proj_zero_fibre_zero"]
theorem seidelChartProjZero_fibreZero (y : Y) :
    seidelChartProjZero k Y (seidelFibreZeroChart k Y y) = y := by
  have h1 : seidelFibreZeroChart k Y y = ⟨seidelMk k seidelZeroVector y,
      (seidelChartZero_mk_iff k Y).mpr
        (show seidelZeroVector.val 0 ≠ 0 from by rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩ :=
    Subtype.ext (seidelFibreZero_apply k Y y)
  rw [h1, seidelChartProjZero_mk k Y (show seidelZeroVector.val 0 ≠ 0 from by
    rw [seidelZeroVector_val_zero]; exact one_ne_zero)]
  simp [seidelZeroVector_val_zero]

/-- The projection of the infinity chart sends the fibre over `[0,1]` identically to `Y`. -/
@[blueprint "seidel_chart_proj_infinity_fibre_infinity"]
theorem seidelChartProjInfinity_fibreInfinity (y : Y) :
    seidelChartProjInfinity k Y (seidelFibreInfinityChart k Y y) = y := by
  have h1 : seidelFibreInfinityChart k Y y = ⟨seidelMk k seidelInfinityVector y,
      (seidelChartInfinity_mk_iff k Y).mpr
        (show seidelInfinityVector.val 1 ≠ 0 from by
          rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩ :=
    Subtype.ext (seidelFibreInfinity_apply k Y y)
  rw [h1, seidelChartProjInfinity_mk k Y (show seidelInfinityVector.val 1 ≠ 0 from by
    rw [seidelInfinityVector_val_one]; exact one_ne_zero)]
  simp [seidelInfinityVector_val_one]

/-- Pullback from the cohomology of the zero chart to the fibre over `[1,0]`. -/
@[blueprint "seidel_chart_zero_pullback"]
def seidelChartZeroPullback :
    torusBorelCohomology Bool ↥(seidelChartZero k Y) →ₐ[ℂ] SeidelFibreCohomology 0 Y :=
  @torusBorelPullback Bool Bool Y ↥(seidelChartZero k Y) _ (seidelFibreAction 0 Y) _ _ _ _
    (seidelFibreAction_continuousSMul 0 Y) inferInstance
    (MonoidHom.id _) continuous_id (seidelFibreZeroChart k Y)
    (fun t y => Subtype.ext (seidelFibreZero_equivariant k Y t y))

/-- Pullback from the fibre over `[1,0]` to the cohomology of the zero chart along the
projection. -/
@[blueprint "seidel_chart_proj_zero_pullback"]
def seidelChartProjZeroPullback :
    SeidelFibreCohomology 0 Y →ₐ[ℂ] torusBorelCohomology Bool ↥(seidelChartZero k Y) :=
  @torusBorelPullback Bool Bool ↥(seidelChartZero k Y) Y _ inferInstance _ (seidelFibreAction 0 Y)
    _ _ inferInstance (seidelFibreAction_continuousSMul 0 Y)
    (MonoidHom.id _) continuous_id (seidelChartProjZeroMap k Y)
    (fun t e => seidelChartProjZero_equivariant k Y t e)

/-- Pullback from the cohomology of the infinity chart to the fibre over `[0,1]`. -/
@[blueprint "seidel_chart_infinity_pullback"]
def seidelChartInfinityPullback :
    torusBorelCohomology Bool ↥(seidelChartInfinity k Y) →ₐ[ℂ] SeidelFibreCohomology k Y :=
  @torusBorelPullback Bool Bool Y ↥(seidelChartInfinity k Y) _ (seidelFibreAction k Y) _ _ _ _
    (seidelFibreAction_continuousSMul k Y) inferInstance
    (MonoidHom.id _) continuous_id (seidelFibreInfinityChart k Y)
    (fun t y => Subtype.ext (seidelFibreInfinity_equivariant k Y t y))

/-- Pullback from the fibre over `[0,1]` to the cohomology of the infinity chart along the
projection. -/
@[blueprint "seidel_chart_proj_infinity_pullback"]
def seidelChartProjInfinityPullback :
    SeidelFibreCohomology k Y →ₐ[ℂ]
      torusBorelCohomology Bool ↥(seidelChartInfinity k Y) :=
  @torusBorelPullback Bool Bool ↥(seidelChartInfinity k Y) Y _ inferInstance _
    (seidelFibreAction k Y) _ _ inferInstance (seidelFibreAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id (seidelChartProjInfinityMap k Y)
    (fun t e => seidelChartProjInfinity_equivariant k Y t e)

/-- The retraction of the zero chart as a continuous map, through the fibre. -/
@[blueprint "seidel_chart_retract_zero_map"]
def seidelChartRetractZeroMap : C(↥(seidelChartZero k Y), ↥(seidelChartZero k Y)) :=
  (seidelFibreZeroChart k Y).comp (seidelChartProjZeroMap k Y)

/-- The retraction of the infinity chart as a continuous map, through the fibre. -/
@[blueprint "seidel_chart_retract_infinity_map"]
def seidelChartRetractInfinityMap : C(↥(seidelChartInfinity k Y), ↥(seidelChartInfinity k Y)) :=
  (seidelFibreInfinityChart k Y).comp (seidelChartProjInfinityMap k Y)

/-- The scaling homotopy of the zero chart starts at the retraction through the fibre. -/
@[blueprint "seidel_chart_homotopy_zero_retract_map"]
theorem seidelChartHomotopyZero_retractMap (e : ↥(seidelChartZero k Y)) :
    seidelChartHomotopyZero k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelChartRetractZeroMap k Y e := by
  obtain ⟨v, y, hv0, hv⟩ := seidelChartZero_exists_mk k Y e
  have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ := Subtype.ext hv
  rw [seidelChartHomotopyZero_zero, he, seidelChartRetractZero_mk k Y hv0]
  apply Subtype.ext
  show seidelMk k seidelZeroVector ((Units.mk0 (v.val 0) hv0) ^ (-k) • y) =
    seidelFibreZero k Y (seidelChartProjZero k Y
      ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩)
  rw [seidelChartProjZero_mk k Y hv0, seidelFibreZero_apply]

/-- The scaling homotopy of the infinity chart starts at the retraction through the fibre. -/
@[blueprint "seidel_chart_homotopy_infinity_retract_map"]
theorem seidelChartHomotopyInfinity_retractMap (e : ↥(seidelChartInfinity k Y)) :
    seidelChartHomotopyInfinity k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelChartRetractInfinityMap k Y e := by
  obtain ⟨v, y, hv1, hv⟩ := seidelChartInfinity_exists_mk k Y e
  have he : e = ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩ := Subtype.ext hv
  rw [seidelChartHomotopyInfinity_zero, he, seidelChartRetractInfinity_mk k Y hv1]
  apply Subtype.ext
  show seidelMk k seidelInfinityVector ((Units.mk0 (v.val 1) hv1) ^ (-k) • y) =
    seidelFibreInfinity k Y (seidelChartProjInfinity k Y
      ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩)
  rw [seidelChartProjInfinity_mk k Y hv1, seidelFibreInfinity_apply]

/-- The scaling homotopy of the zero chart starts at the projection to the fibre followed by the
inclusion of the fibre. -/
@[blueprint "seidel_chart_homotopy_zero_start"]
theorem seidelChartHomotopyZero_start (e : ↥(seidelChartZero k Y)) :
    seidelChartHomotopyZero k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelFibreZeroChart k Y (seidelChartProjZeroMap k Y e) :=
  seidelChartHomotopyZero_retractMap k Y e

/-- The scaling homotopy of the infinity chart starts at the projection to the fibre followed by
the inclusion of the fibre. -/
@[blueprint "seidel_chart_homotopy_infinity_start"]
theorem seidelChartHomotopyInfinity_start (e : ↥(seidelChartInfinity k Y)) :
    seidelChartHomotopyInfinity k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelFibreInfinityChart k Y (seidelChartProjInfinityMap k Y e) :=
  seidelChartHomotopyInfinity_retractMap k Y e

/-- Pullback from the Seidel space to the zero chart along the inclusion. -/
@[blueprint "seidel_chart_zero_inclusion_pullback"]
def seidelChartZeroInclusionPullback :
    torusBorelCohomology Bool (SeidelSpace k Y) →ₐ[ℂ]
      torusBorelCohomology Bool ↥(seidelChartZero k Y) :=
  @torusBorelPullback Bool Bool ↥(seidelChartZero k Y) (SeidelSpace k Y) _ inferInstance _
    inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartZero k Y), SeidelSpace k Y))
    (fun t e => rfl)

/-- Pullback from the Seidel space to the infinity chart along the inclusion. -/
@[blueprint "seidel_chart_infinity_inclusion_pullback"]
def seidelChartInfinityInclusionPullback :
    torusBorelCohomology Bool (SeidelSpace k Y) →ₐ[ℂ]
      torusBorelCohomology Bool ↥(seidelChartInfinity k Y) :=
  @torusBorelPullback Bool Bool ↥(seidelChartInfinity k Y) (SeidelSpace k Y) _ inferInstance _
    inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id
    (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(↥(seidelChartInfinity k Y), SeidelSpace k Y))
    (fun t e => rfl)

/-- Restriction from the Seidel space to the fibre over `[1,0]` factors through the zero
chart. -/
@[blueprint "seidel_restrict_zero_chart"]
theorem seidelRestrictZero_chart :
    seidelRestrictZero k Y = (seidelChartZeroPullback k Y).comp
      (seidelChartZeroInclusionPullback k Y) := by
  show seidelRestrictZero k Y =
    (@torusBorelPullback Bool Bool Y ↥(seidelChartZero k Y) _ (seidelFibreAction 0 Y) _ _ _ _
      (seidelFibreAction_continuousSMul 0 Y) inferInstance
      (MonoidHom.id _) continuous_id (seidelFibreZeroChart k Y)
      (fun t y => Subtype.ext (seidelFibreZero_equivariant k Y t y))).comp
      (@torusBorelPullback Bool Bool ↥(seidelChartZero k Y) (SeidelSpace k Y) _ inferInstance _
        inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartZero k Y), SeidelSpace k Y))
        (fun t e => rfl))
  rw [seidelRestrictZero_eq]
  letI := seidelFibreAction 0 Y
  letI := seidelFibreAction_continuousSMul 0 Y
  letI := seidelSpaceAction_continuousSMul k Y
  erw [← torusBorelPullback_comp]
  case hf =>
    intro t y
    change seidelFibreZero k Y (t • y) = t • seidelFibreZero k Y y
    exact seidelFibreZero_equivariant k Y t y
  rfl

/-- Restriction from the Seidel space to the fibre over `[0,1]` factors through the infinity
chart. -/
@[blueprint "seidel_restrict_infinity_chart"]
theorem seidelRestrictInfinity_chart :
    seidelRestrictInfinity k Y = (seidelChartInfinityPullback k Y).comp
      (seidelChartInfinityInclusionPullback k Y) := by
  show seidelRestrictInfinity k Y =
    (@torusBorelPullback Bool Bool Y ↥(seidelChartInfinity k Y) _ (seidelFibreAction k Y) _ _ _ _
      (seidelFibreAction_continuousSMul k Y) inferInstance
      (MonoidHom.id _) continuous_id (seidelFibreInfinityChart k Y)
      (fun t y => Subtype.ext (seidelFibreInfinity_equivariant k Y t y))).comp
      (@torusBorelPullback Bool Bool ↥(seidelChartInfinity k Y) (SeidelSpace k Y) _ inferInstance _
        inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(↥(seidelChartInfinity k Y), SeidelSpace k Y))
        (fun t e => rfl))
  rw [seidelRestrictInfinity_eq]
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  letI := seidelSpaceAction_continuousSMul k Y
  erw [← torusBorelPullback_comp]
  case hf =>
    intro t y
    change seidelFibreInfinity k Y (t • y) = t • seidelFibreInfinity k Y y
    exact seidelFibreInfinity_equivariant k Y t y
  rfl

/-- The pullback from the zero chart to its fibre is the torus Borel pullback along the fibre
inclusion. -/
@[blueprint "seidel_chart_zero_pullback_eq"]
theorem seidelChartZeroPullback_eq :
    seidelChartZeroPullback k Y =
      @torusBorelPullback Bool Bool Y ↥(seidelChartZero k Y) _ (seidelFibreAction 0 Y) _ _ _ _
        (seidelFibreAction_continuousSMul 0 Y) inferInstance
        (MonoidHom.id _) continuous_id (seidelFibreZeroChart k Y)
        (fun t y => by
          apply Subtype.ext
          show seidelFibreZero k Y (seidelFibreCharacter 0 t • y) =
            t • seidelFibreZero k Y y
          exact seidelFibreZero_equivariant k Y t y) := by
  simp only [seidelChartZeroPullback]

/-- The pullback from the fibre to the zero chart is the torus Borel pullback along the chart
projection. -/
@[blueprint "seidel_chart_proj_zero_pullback_eq"]
theorem seidelChartProjZeroPullback_eq :
    seidelChartProjZeroPullback k Y =
      @torusBorelPullback Bool Bool ↥(seidelChartZero k Y) Y _ inferInstance _ (seidelFibreAction 0 Y)
        _ _ inferInstance (seidelFibreAction_continuousSMul 0 Y)
        (MonoidHom.id _) continuous_id (seidelChartProjZeroMap k Y)
        (fun t e => by
          show seidelChartProjZero k Y (t • e) = seidelFibreCharacter 0 t •
            seidelChartProjZero k Y e
          exact seidelChartProjZero_equivariant k Y t e) := by
  simp only [seidelChartProjZeroPullback]

/-- The pullback from the infinity chart to its fibre is the torus Borel pullback along the
fibre inclusion. -/
@[blueprint "seidel_chart_infinity_pullback_eq"]
theorem seidelChartInfinityPullback_eq :
    seidelChartInfinityPullback k Y =
      @torusBorelPullback Bool Bool Y ↥(seidelChartInfinity k Y) _ (seidelFibreAction k Y) _ _ _ _
        (seidelFibreAction_continuousSMul k Y) inferInstance
        (MonoidHom.id _) continuous_id (seidelFibreInfinityChart k Y)
        (fun t y => by
          apply Subtype.ext
          show seidelFibreInfinity k Y (seidelFibreCharacter k t • y) =
            t • seidelFibreInfinity k Y y
          exact seidelFibreInfinity_equivariant k Y t y) := by
  simp only [seidelChartInfinityPullback]

/-- The pullback from the fibre to the infinity chart is the torus Borel pullback along the
chart projection. -/
@[blueprint "seidel_chart_proj_infinity_pullback_eq"]
theorem seidelChartProjInfinityPullback_eq :
    seidelChartProjInfinityPullback k Y =
      @torusBorelPullback Bool Bool ↥(seidelChartInfinity k Y) Y _ inferInstance _
        (seidelFibreAction k Y) _ _ inferInstance (seidelFibreAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id (seidelChartProjInfinityMap k Y)
        (fun t e => by
          show seidelChartProjInfinity k Y (t • e) = seidelFibreCharacter k t •
            seidelChartProjInfinity k Y e
          exact seidelChartProjInfinity_equivariant k Y t e) := by
  simp only [seidelChartProjInfinityPullback]

/-- The pullback from the Seidel space to the zero chart is the torus Borel pullback along the
chart inclusion. -/
@[blueprint "seidel_chart_zero_inclusion_pullback_eq"]
theorem seidelChartZeroInclusionPullback_eq :
    seidelChartZeroInclusionPullback k Y =
      @torusBorelPullback Bool Bool ↥(seidelChartZero k Y) (SeidelSpace k Y) _ inferInstance _
        inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(seidelChartZero k Y), SeidelSpace k Y))
        (fun t e => rfl) := by
  simp only [seidelChartZeroInclusionPullback]

/-- The pullback from the Seidel space to the infinity chart is the torus Borel pullback along
the chart inclusion. -/
@[blueprint "seidel_chart_infinity_inclusion_pullback_eq"]
theorem seidelChartInfinityInclusionPullback_eq :
    seidelChartInfinityInclusionPullback k Y =
      @torusBorelPullback Bool Bool ↥(seidelChartInfinity k Y) (SeidelSpace k Y) _ inferInstance _
        inferInstance _ _ inferInstance (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(↥(seidelChartInfinity k Y), SeidelSpace k Y))
        (fun t e => rfl) := by
  simp only [seidelChartInfinityInclusionPullback]

/-- The zero-chart projection map at a point. -/
@[blueprint "seidel_chart_proj_zero_map_apply"]
theorem seidelChartProjZeroMap_apply (e : ↥(seidelChartZero k Y)) :
    seidelChartProjZeroMap k Y e = seidelChartProjZero k Y e := by
  simp only [seidelChartProjZeroMap]
  rfl

/-- The infinity-chart projection map at a point. -/
@[blueprint "seidel_chart_proj_infinity_map_apply"]
theorem seidelChartProjInfinityMap_apply (e : ↥(seidelChartInfinity k Y)) :
    seidelChartProjInfinityMap k Y e = seidelChartProjInfinity k Y e := by
  simp only [seidelChartProjInfinityMap]
  rfl

/-- The fibre inclusion into the zero chart at a point. -/
@[blueprint "seidel_fibre_zero_chart_apply"]
theorem seidelFibreZeroChart_apply (y : Y) :
    seidelFibreZeroChart k Y y =
      ⟨seidelFibreZero k Y y, seidelFibreZero_mem_chartZero k Y y⟩ := by
  simp only [seidelFibreZeroChart]
  rfl

/-- The fibre inclusion into the infinity chart at a point. -/
@[blueprint "seidel_fibre_infinity_chart_apply"]
theorem seidelFibreInfinityChart_apply (y : Y) :
    seidelFibreInfinityChart k Y y =
      ⟨seidelFibreInfinity k Y y, seidelFibreInfinity_mem_chartInfinity k Y y⟩ := by
  simp only [seidelFibreInfinityChart]
  rfl

end

end HodgeAtoms
