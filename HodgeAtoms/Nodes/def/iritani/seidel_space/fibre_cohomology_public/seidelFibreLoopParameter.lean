module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass_central

public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]






/-- The loop parameter `z` in the equivariant cohomology of a fibre. -/
def seidelFibreLoopParameter : SeidelFibreCohomology k Y :=
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  torusBorelCharacterClass Bool Y (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
    (continuous_apply false)

/-- The map `H_T^*(Y)[z] → H^*_{T × ℂˣ}(Y)` for the action of a fibre: pullback along the fibre
character on coefficients, with `z` going to the loop parameter. -/
@[blueprint "seidel_fibre_from_loop"]
def seidelFibreFromLoop : BorelLoopCohomologyRing Y ℂ →ₐ[ℂ] SeidelFibreCohomology k Y where
  toRingHom := Polynomial.eval₂RingHom' (seidelFibrePullback k Y).toRingHom
    (seidelFibreLoopParameter k Y) (fun a =>
      letI := seidelFibreAction k Y
      letI := seidelFibreAction_continuousSMul k Y
      torusBorelCharacterClass_central Bool Y _ _ _)
  commutes' c := by
    change Polynomial.eval₂ (seidelFibrePullback k Y).toRingHom (seidelFibreLoopParameter k Y)
      (Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) c)) = _
    rw [Polynomial.eval₂_C]
    exact (seidelFibrePullback k Y).commutes c


end

section





end

end HodgeAtoms
