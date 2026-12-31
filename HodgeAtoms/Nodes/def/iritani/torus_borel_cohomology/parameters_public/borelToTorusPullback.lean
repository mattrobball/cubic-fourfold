module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique.bijective
public import TauCeti.Topology.Algebra.Module.FiniteDimension

public noncomputable section

open CategoryTheory

namespace HodgeAtoms




section

variable {ι Y Z : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- Pullback from rank-one Borel cohomology to torus-equivariant Borel cohomology along a map
equivariant for a continuous character of the torus. -/
@[blueprint "borel_to_torus_pullback"]
def borelToTorusPullback (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ) (f : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = χ t • f y) :
    BorelCohomologyRing Z ℂ →ₐ[ℂ] torusBorelCohomology ι Y :=
  letI := unitTorusAction Z
  letI : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  (torusBorelPullback (κ := Unit) (Z := Z) (MonoidHom.pi fun _ => χ)
    (continuous_pi fun _ => hχ) f hf).comp
    (unitTorusBorelComparison_existsUnique Z).choose.toAlgHom

/-- Pullback from rank-one Borel cohomology along a character sends a class supported in a
single degree to a class of that pure degree. -/
@[blueprint "borel_to_torus_pullback_mem_degree_support"]
theorem borelToTorusPullback_mem_degree_support (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = χ t • f y) {j : ℕ}
    {y : BorelCohomologyRing Z ℂ} (hy : ∀ k, k ≠ j → y k = 0) :
    borelToTorusPullback χ hχ f hf y ∈ torusBorelDegree ι Y (j : ℤ) := by
  letI := unitTorusAction Z
  letI : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hcomp := (unitTorusBorelComparison_existsUnique Z).choose_spec.1
  have hUnit : (unitTorusBorelComparison_existsUnique Z).choose.toAlgHom y ∈
      torusBorelDegree Unit Z (j : ℤ) := by
    rw [torusBorelDegree_mem_iff]
    intro m k hk
    exact unitTorusBorel_mem_degree_of_component Z
      (unitTorusBorelComparison_existsUnique Z).choose.toAlgHom
      (fun k x n h => hcomp k x n h) hy m k (by omega)
  show (torusBorelPullback (κ := Unit) (Z := Z) (MonoidHom.pi fun _ => χ)
      (continuous_pi fun _ => hχ) f hf)
    ((unitTorusBorelComparison_existsUnique Z).choose.toAlgHom y) ∈ _
  exact torusBorelPullback_mem_torusBorelDegree (MonoidHom.pi fun _ => χ)
    (continuous_pi fun _ => hχ) f hf hUnit

end





end HodgeAtoms
