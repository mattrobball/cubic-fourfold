module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

namespace HodgeAtoms





variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]





/-- The transport preserves cohomological degrees. -/
@[blueprint "seidel_transport_degree"]
theorem seidelTransport_degree (w : ℤ) :
    ((seidelFibreGrading 0 Y).piece w).map (seidelTransport k Y).toLinearMap =
      (seidelFibreGrading k Y).piece w := by
  have forward_equivariant (t : Bool → ℂˣ) (y : Y) :
      @SMul.smul (Bool → ℂˣ) Y (seidelFibreAction k Y).toSMul t y =
        @SMul.smul (Bool → ℂˣ) Y (seidelFibreAction 0 Y).toSMul
          (seidelTorusShear k t) y := by
    change seidelFibreCharacter k t • y = seidelFibreCharacter 0 (seidelTorusShear k t) • y
    rw [seidelFibreCharacter_zero_shear]
  have inverse_equivariant (t : Bool → ℂˣ) (y : Y) :
      @SMul.smul (Bool → ℂˣ) Y (seidelFibreAction 0 Y).toSMul t y =
        @SMul.smul (Bool → ℂˣ) Y (seidelFibreAction k Y).toSMul
          (seidelTorusShear (-k) t) y := by
    change seidelFibreCharacter 0 t • y =
      seidelFibreCharacter k (seidelTorusShear (-k) t) • y
    rw [← seidelFibreCharacter_zero_shear k, seidelTorusShear_neg_apply]
  let inverse : SeidelFibreCohomology k Y →ₐ[ℂ] SeidelFibreCohomology 0 Y :=
    @torusBorelPullback Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction k Y) _ _
      (seidelFibreAction_continuousSMul 0 Y) (seidelFibreAction_continuousSMul k Y)
      (seidelTorusShear (-k)) (seidelTorusShear_continuous (-k)) (ContinuousMap.id Y)
      inverse_equivariant
  have left : Function.LeftInverse inverse (seidelTransportHom k Y) := by
    rw [seidelTransportHom_def]
    exact @torusBorelPullback_leftInverse Bool Bool Y Y _ (seidelFibreAction k Y) _
      (seidelFibreAction 0 Y) _ _ (seidelFibreAction_continuousSMul k Y)
      (seidelFibreAction_continuousSMul 0 Y)
      (seidelTorusShear k) (seidelTorusShear_continuous k) (ContinuousMap.id Y) forward_equivariant
      (seidelTorusShear (-k)) (seidelTorusShear_continuous (-k)) (ContinuousMap.id Y)
      inverse_equivariant (seidelTorusShear_neg_apply k) (fun _ => rfl)
  have right : Function.RightInverse inverse (seidelTransportHom k Y) := by
    rw [seidelTransportHom_def]
    exact @torusBorelPullback_leftInverse Bool Bool Y Y _ (seidelFibreAction 0 Y) _
      (seidelFibreAction k Y) _ _ (seidelFibreAction_continuousSMul 0 Y)
      (seidelFibreAction_continuousSMul k Y)
      (seidelTorusShear (-k)) (seidelTorusShear_continuous (-k)) (ContinuousMap.id Y)
      inverse_equivariant
      (seidelTorusShear k) (seidelTorusShear_continuous k) (ContinuousMap.id Y) forward_equivariant
      (fun t => by simpa only [neg_neg] using seidelTorusShear_neg_apply (-k) t) (fun _ => rfl)
  have forward_mem {x : SeidelFibreCohomology 0 Y}
      (hx : x ∈ (seidelFibreGrading 0 Y).piece w) :
      seidelTransportHom k Y x ∈ (seidelFibreGrading k Y).piece w := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
    have hx' : x ∈ @torusBorelDegree Bool Y _ (seidelFibreAction 0 Y) w := by
      letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
      rw [← torusBorelGrading_piece]
      exact hx
    rw [seidelTransportHom_def]
    have hmem := @torusBorelPullback_mem_torusBorelDegree Bool Bool Y Y _ (seidelFibreAction k Y)
      _ (seidelFibreAction 0 Y) inferInstance inferInstance
      (seidelFibreAction_continuousSMul k Y) (seidelFibreAction_continuousSMul 0 Y)
      (seidelTorusShear k) (seidelTorusShear_continuous k)
      (ContinuousMap.id Y) forward_equivariant w x hx'
    rw [torusBorelGrading_piece]
    exact hmem
  have inverse_mem {x : SeidelFibreCohomology k Y}
      (hx : x ∈ (seidelFibreGrading k Y).piece w) :
      inverse x ∈ (seidelFibreGrading 0 Y).piece w := by
    letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction 0 Y
    have hx' : x ∈ @torusBorelDegree Bool Y _ (seidelFibreAction k Y) w := by
      letI : MulAction (Bool → ℂˣ) Y := seidelFibreAction k Y
      rw [← torusBorelGrading_piece]
      exact hx
    have hmem := @torusBorelPullback_mem_torusBorelDegree Bool Bool Y Y _ (seidelFibreAction 0 Y)
      _ (seidelFibreAction k Y) inferInstance inferInstance
      (seidelFibreAction_continuousSMul 0 Y) (seidelFibreAction_continuousSMul k Y)
      (seidelTorusShear (-k))
      (seidelTorusShear_continuous (-k)) (ContinuousMap.id Y) inverse_equivariant w x hx'
    rw [torusBorelGrading_piece]
    exact hmem
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have htransport : seidelTransport k Y y = seidelTransportHom k Y y :=
      AlgEquiv.ofBijective_apply (seidelTransportHom k Y)
        (seidelTransportHom_bijective k Y) y
    rw [← hxy, AlgEquiv.toLinearMap_apply, htransport]
    exact forward_mem hy
  · intro hx
    refine ⟨inverse x, inverse_mem hx, ?_⟩
    have htransport : seidelTransport k Y (inverse x) = seidelTransportHom k Y (inverse x) :=
      AlgEquiv.ofBijective_apply (seidelTransportHom k Y)
        (seidelTransportHom_bijective k Y) (inverse x)
    rw [AlgEquiv.toLinearMap_apply, htransport]
    exact right x


end HodgeAtoms
