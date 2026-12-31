module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp

public section

namespace HodgeAtoms

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The transport `Φ_k` takes the loop parameter of the fibre over `[1,0]` to the loop parameter
of the fibre over `[0,1]`. -/
@[blueprint "seidel_transport_loop_parameter"]
theorem seidelTransport_loopParameter :
    seidelTransport k Y (seidelFibreLoopParameter 0 Y) = seidelFibreLoopParameter k Y := by
  have hχ : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (seidelTorusShear k) =
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false := MonoidHom.ext fun _ => rfl
  rw [seidelTransport, AlgEquiv.ofBijective_apply, seidelTransportHom_def,
    seidelFibreLoopParameter_def, seidelFibreLoopParameter_def]
  refine (@torusBorelPullback_characterClass Bool Bool Y Y _ _ _ (seidelFibreAction k Y)
    (seidelFibreAction_continuousSMul k Y) _ (seidelFibreAction 0 Y)
    (seidelFibreAction_continuousSMul 0 Y) (seidelTorusShear k) (seidelTorusShear_continuous k)
    (ContinuousMap.id Y) _ (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
    (continuous_apply false)).trans ?_
  congr 1 <;> exact hχ

/-- The transport `Φ_k` is linear over multiplication by the loop parameter. -/
@[blueprint "seidel_transport_loop_parameter_mul"]
theorem seidelTransport_loopParameter_mul (x : SeidelFibreCohomology 0 Y) :
    seidelTransport k Y (seidelFibreLoopParameter 0 Y * x) =
      seidelFibreLoopParameter k Y * seidelTransport k Y x :=
  ((seidelTransport k Y).map_mul _ _).trans
    (congrArg (· * seidelTransport k Y x) (seidelTransport_loopParameter k Y))

end HodgeAtoms
