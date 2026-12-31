module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import TauCeti.AlgebraicTopology.Cohomology.Point

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The inclusion of the overlap into the zero chart. -/
@[blueprint "seidel_overlap_chart_zero_incl_map"]
def seidelOverlapChartZeroInclMap : C(SeidelOverlap k Y, ↥(seidelChartZero k Y)) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, Continuous.subtype_mk continuous_subtypeVal _⟩

/-- The inclusion of the overlap into the zero chart at a point. -/
@[blueprint "seidel_overlap_chart_zero_incl_map_apply"]
theorem seidelOverlapChartZeroInclMap_apply (x : SeidelOverlap k Y) :
    seidelOverlapChartZeroInclMap k Y x = ⟨x.1, x.2.1⟩ := by
  simp only [seidelOverlapChartZeroInclMap]
  rfl

/-- The inclusion of the overlap into the infinity chart. -/
@[blueprint "seidel_overlap_chart_infinity_incl_map"]
def seidelOverlapChartInfinityInclMap : C(SeidelOverlap k Y, ↥(seidelChartInfinity k Y)) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, Continuous.subtype_mk continuous_subtypeVal _⟩

/-- The inclusion of the overlap into the infinity chart at a point. -/
@[blueprint "seidel_overlap_chart_infinity_incl_map_apply"]
theorem seidelOverlapChartInfinityInclMap_apply (x : SeidelOverlap k Y) :
    seidelOverlapChartInfinityInclMap k Y x = ⟨x.1, x.2.2⟩ := by
  simp only [seidelOverlapChartInfinityInclMap]
  rfl

/-- The zero-chart projection of the overlap after the overlap homeomorphism inverse is the
first projection. -/
@[blueprint "seidel_overlap_proj_zero_homeomorph_symm"]
theorem seidelOverlapProjZeroMap_homeomorph_symm (p : Y × ℂˣ) :
    seidelOverlapProjZeroMap k Y ((seidelOverlapHomeomorph k Y).symm p) = p.1 := by
  rw [← seidelOverlapHomeomorph_fst_apply]
  exact congrArg Prod.fst ((seidelOverlapHomeomorph k Y).right_inv p)

/-- The infinity-chart projection of the overlap after the overlap homeomorphism inverse. -/
@[blueprint "seidel_overlap_proj_infinity_homeomorph_symm"]
theorem seidelOverlapProjInfinityMap_homeomorph_symm (p : Y × ℂˣ) :
    seidelOverlapProjInfinityMap k Y ((seidelOverlapHomeomorph k Y).symm p) =
      (p.2) ^ (-k) • p.1 := by
  obtain ⟨y, c⟩ := p
  set x := (seidelOverlapHomeomorph k Y).symm (y, c) with hxdef
  obtain ⟨v, y', h0, h1, hv⟩ := seidelOverlap_exists k Y x
  have hsub0 : (⟨x.1, x.2.1⟩ : ↥(seidelChartZero k Y)) =
      ⟨seidelMk k v y', (seidelChartZero_mk_iff k Y).mpr h0⟩ := Subtype.ext hv.symm
  have hsub1 : (⟨x.1, x.2.2⟩ : ↥(seidelChartInfinity k Y)) =
      ⟨seidelMk k v y', (seidelChartInfinity_mk_iff k Y).mpr h1⟩ := Subtype.ext hv.symm
  have hproj0 : seidelOverlapProjZeroMap k Y x =
      (Units.mk0 (v.val 0) h0) ^ (-k) • y' := by
    rw [seidelOverlapProjZeroMap_apply, hsub0]
    exact seidelChartProjZero_mk k Y h0
  have hratio : seidelOverlapRatio k Y x =
      Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0 := by
    have hsub : x = ⟨seidelMk k v y', (seidelChartZero_mk_iff k Y).mpr h0,
        (seidelChartInfinity_mk_iff k Y).mpr h1⟩ := Subtype.ext hv.symm
    rw [hsub]
    exact seidelOverlapRatio_mk k Y h0 h1
  have hfst : (Units.mk0 (v.val 0) h0) ^ (-k) • y' = y := by
    rw [← hproj0]
    exact seidelOverlapProjZeroMap_homeomorph_symm k Y (y, c)
  have hrat : Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0 = c := by
    rw [← hratio]
    have h2 := congrArg Prod.snd
      (Homeomorph.apply_symm_apply (seidelOverlapHomeomorph k Y) (y, c))
    rw [seidelOverlapHomeomorph_snd_apply] at h2
    exact h2
  rw [seidelOverlapProjInfinityMap_apply, hsub1, seidelChartProjInfinity_mk k Y h1,
    ← hfst, ← hrat, div_zpow, smul_smul]
  congr 1
  exact (div_mul_cancel _ _).symm

/-- The shear map on `Y × ℂˣ` sending `(y, c)` to `(c^(-k) • y, c)`. -/
@[blueprint "seidel_prod_shear_map"]
def seidelProdShearMap : C(Y × ℂˣ, Y × ℂˣ) :=
  ⟨fun p => ((p.2) ^ (-k) • p.1, p.2), by
    have hzpow : Continuous fun p : Y × ℂˣ => (p.2) ^ (-k) := by fun_prop
    exact (hzpow.smul continuous_fst).prodMk continuous_snd⟩

/-- The shear map at a point. -/
@[blueprint "seidel_prod_shear_map_apply"]
theorem seidelProdShearMap_apply (p : Y × ℂˣ) :
    seidelProdShearMap k Y p = ((p.2) ^ (-k) • p.1, p.2) := by
  simp only [seidelProdShearMap]
  rfl

/-- The shear map is equivariant for the Seidel torus shear. -/
@[blueprint "seidel_prod_shear_map_equivariant"]
theorem seidelProdShearMap_equivariant (t : Bool → ℂˣ) (p : Y × ℂˣ) :
    seidelProdShearMap k Y (t • p) = seidelTorusShear k t • seidelProdShearMap k Y p := by
  apply Prod.ext
  · show ((t false * p.2) ^ (-k)) • (t true • p.1) =
      (t true * t false ^ (-k)) • ((p.2) ^ (-k) • p.1)
    simp only [mul_zpow, smul_smul]
    congr 1
    ac_rfl
  · rfl

/-- The first projection from `Y × ℂˣ` to the fibre over `[1,0]` is equivariant for the
identity homomorphism. -/
@[blueprint "seidel_prod_fst_equivariant"]
theorem seidelProdFst_equivariant (t : Bool → ℂˣ) (p : Y × ℂˣ) :
    ContinuousMap.fst (t • p) =
      letI := seidelFibreAction 0 Y
      (MonoidHom.id (Bool → ℂˣ)) t • ContinuousMap.fst p := by
  show t true • p.1 = seidelFibreCharacter 0 t • p.1
  have hchar : seidelFibreCharacter 0 t = t true := by
    change t true * t false ^ (-(0 : ℤ)) = t true
    simp
  rw [hchar]

/-- The action of the two-dimensional torus on the fibre over `[1,0]`: the first factor acts on
`Y` and the second factor trivially. -/
@[blueprint "seidel_fibre_action_zero"]
local instance seidelFibreActionZero : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y

/-- The action of the two-dimensional torus on the fibre over `[1,0]` is continuous. -/
@[blueprint "seidel_fibre_action_zero_continuous"]
local instance seidelFibreActionZero_continuousSMul : ContinuousSMul (Bool → ℂˣ) Y :=
  seidelFibreAction_continuousSMul 0 Y

end

end HodgeAtoms
