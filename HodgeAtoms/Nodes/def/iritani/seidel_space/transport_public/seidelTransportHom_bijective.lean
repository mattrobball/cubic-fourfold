module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api

@[expose] public noncomputable section

namespace HodgeAtoms





variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]


/-- The transport between the two fibres is bijective. -/
@[blueprint "seidel_transport_bijective"]
theorem seidelTransportHom_bijective : Function.Bijective (seidelTransportHom k Y) := by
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
  exact ⟨left.injective, right.surjective⟩





end HodgeAtoms
