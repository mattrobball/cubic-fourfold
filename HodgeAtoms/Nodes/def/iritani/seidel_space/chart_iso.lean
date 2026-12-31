module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pullback_two_step
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public noncomputable section

namespace HodgeAtoms

section

variable {ι Y Z : Type} [Finite ι] [TopologicalSpace Y] [aY : MulAction (ι → ℂˣ) Y]
  [cY : ContinuousSMul (ι → ℂˣ) Y] [TopologicalSpace Z] [aZ : MulAction (ι → ℂˣ) Z]
  [cZ : ContinuousSMul (ι → ℂˣ) Z]

/-- If the composite `g ∘ f` of two equivariant maps is equivariantly homotopic to the identity,
then pulling back along `g` and then along `f` gives the class back. -/
@[blueprint "torus_borel_pullback_of_homotopy_id"]
theorem torusBorelPullback_of_homotopy_id (f : C(Z, Y))
    (hf : ∀ (t : ι → ℂˣ) (z : Z), f (t • z) = t • f z) (g : C(Y, Z))
    (hg : ∀ (t : ι → ℂˣ) (y : Y), g (t • y) = t • g y) (H : C(unitInterval × Z, Z))
    (hH : ∀ (s : unitInterval) (t : ι → ℂˣ) (z : Z), H (s, t • z) = t • H (s, z))
    (h0 : ∀ z, H (⟨0, by simp [unitInterval]⟩, z) = g (f z))
    (h1 : ∀ z, H (⟨1, by simp [unitInterval]⟩, z) = z) (x : torusBorelCohomology ι Z) :
    torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id f hf
      (torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id g hg x) = x := by
  have hgf : ∀ (t : ι → ℂˣ) (z : Z), (g.comp f) (t • z) = t • (g.comp f) z := fun t z =>
    (congrArg g (hf t z)).trans (hg t (f z))
  exact (torusBorelPullback_pullback (MonoidHom.id (ι → ℂˣ)) continuous_id
      (MonoidHom.id (ι → ℂˣ)) continuous_id f hf g hg (MonoidHom.id (ι → ℂˣ)) continuous_id
      (g.comp f) hgf (fun _ => rfl) (fun _ => rfl) x).trans
    ((DFunLike.congr_fun (torusBorelPullback_homotopy (MonoidHom.id (ι → ℂˣ)) continuous_id
      (g.comp f) (ContinuousMap.id Z) hgf (fun _ _ => rfl) H hH h0 h1) x).trans
      (DFunLike.congr_fun torusBorelPullback_id x))

end

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The fibre inclusion pullback after the zero-chart projection pullback is the identity. -/
@[blueprint "seidel_chart_zero_pullback_proj_zero"]
theorem seidelChartZeroPullback_projZero (a : SeidelFibreCohomology 0 Y) :
    seidelChartZeroPullback k Y (seidelChartProjZeroPullback k Y a) = a := by
  rw [seidelChartZeroPullback_eq, seidelChartProjZeroPullback_eq]
  letI := seidelFibreAction 0 Y
  letI := seidelFibreAction_continuousSMul 0 Y
  exact torusBorelPullback_leftInverse (MonoidHom.id _) continuous_id
    (seidelChartProjZeroMap k Y) _ (MonoidHom.id _) continuous_id (seidelFibreZeroChart k Y) _
    (fun _ => rfl) (fun y => by
      rw [seidelChartProjZeroMap_apply]
      exact seidelChartProjZero_fibreZero k Y y) a

/-- The zero-chart projection pullback after the fibre inclusion pullback is the identity. -/
@[blueprint "seidel_chart_proj_zero_pullback_zero"]
theorem seidelChartProjZeroPullback_zero
    (γ : torusBorelCohomology Bool ↥(seidelChartZero k Y)) :
    seidelChartProjZeroPullback k Y (seidelChartZeroPullback k Y γ) = γ := by
  rw [seidelChartZeroPullback_eq, seidelChartProjZeroPullback_eq]
  exact torusBorelPullback_of_homotopy_id (aY := seidelFibreAction 0 Y)
    (cY := seidelFibreAction_continuousSMul 0 Y) (seidelChartProjZeroMap k Y) _
    (seidelFibreZeroChart k Y) _
    ⟨seidelChartHomotopyZero k Y, seidelChartHomotopyZero_continuous k Y⟩
    (fun s t e => seidelChartHomotopyZero_equivariant k Y s t e)
    (fun e => seidelChartHomotopyZero_start k Y e)
    (fun e => seidelChartHomotopyZero_one k Y e) γ

/-- The fibre inclusion pullback after the infinity-chart projection pullback is the identity. -/
@[blueprint "seidel_chart_infinity_pullback_proj_infinity"]
theorem seidelChartInfinityPullback_projInfinity (a : SeidelFibreCohomology k Y) :
    seidelChartInfinityPullback k Y (seidelChartProjInfinityPullback k Y a) = a := by
  rw [seidelChartInfinityPullback_eq, seidelChartProjInfinityPullback_eq]
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  exact torusBorelPullback_leftInverse (MonoidHom.id _) continuous_id
    (seidelChartProjInfinityMap k Y) _ (MonoidHom.id _) continuous_id (seidelFibreInfinityChart k Y) _
    (fun _ => rfl) (fun y => by
      rw [seidelChartProjInfinityMap_apply]
      exact seidelChartProjInfinity_fibreInfinity k Y y) a

/-- The infinity-chart projection pullback after the fibre inclusion pullback is the identity. -/
@[blueprint "seidel_chart_proj_infinity_pullback_infinity"]
theorem seidelChartProjInfinityPullback_infinity
    (γ : torusBorelCohomology Bool ↥(seidelChartInfinity k Y)) :
    seidelChartProjInfinityPullback k Y (seidelChartInfinityPullback k Y γ) = γ := by
  rw [seidelChartInfinityPullback_eq, seidelChartProjInfinityPullback_eq]
  exact torusBorelPullback_of_homotopy_id (aY := seidelFibreAction k Y)
    (cY := seidelFibreAction_continuousSMul k Y) (seidelChartProjInfinityMap k Y) _
    (seidelFibreInfinityChart k Y) _
    ⟨seidelChartHomotopyInfinity k Y, seidelChartHomotopyInfinity_continuous k Y⟩
    (fun s t e => seidelChartHomotopyInfinity_equivariant k Y s t e)
    (fun e => seidelChartHomotopyInfinity_start k Y e)
    (fun e => seidelChartHomotopyInfinity_one k Y e) γ

end HodgeAtoms
