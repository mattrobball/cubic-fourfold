module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback

public noncomputable section

open CategoryTheory

namespace HodgeAtoms




section

variable {ι Y Z : Type} [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
  [ContinuousSMul (ι → ℂˣ) Y] [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]


end

/-- The equivariant parameter of a continuous character of the torus, in degree two: the pullback
of the weight-one class of a point. -/
@[blueprint "torus_borel_character_class"]
def torusBorelCharacterClass (ι Y : Type) [Finite ι] [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y]
    [ContinuousSMul (ι → ℂˣ) Y] (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ) :
    torusBorelCohomology ι Y :=
  letI : MulAction ℂˣ PUnit.{1} := Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  borelToTorusPullback χ hχ (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
    (borelLambda PUnit.{1} ℂ)

/-- The equivariant parameter of a continuous character has pure degree two. -/
@[blueprint "torus_borel_character_class_mem_degree"]
theorem torusBorelCharacterClass_mem_degree (ι Y : Type) [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y] (χ : (ι → ℂˣ) →* ℂˣ)
    (hχ : Continuous χ) :
    torusBorelCharacterClass ι Y χ hχ ∈ torusBorelDegree ι Y 2 := by
  letI : MulAction ℂˣ PUnit.{1} := Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  show borelToTorusPullback χ hχ (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
      (borelLambda PUnit.{1} ℂ) ∈ _
  apply borelToTorusPullback_mem_degree_support
  intro k hk
  exact DirectSum.of_eq_of_ne _ _ _ hk




end HodgeAtoms
