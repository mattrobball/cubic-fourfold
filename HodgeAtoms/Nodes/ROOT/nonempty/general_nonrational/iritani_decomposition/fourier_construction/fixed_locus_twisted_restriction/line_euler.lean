module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_cap

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
variable {k : Type u} [Field k]
local notation "GT" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2


/-- The cap for a presented rank-one twist is the character Euler
factor of its ordinary line. -/
theorem bigJFixed_line_euler (F : AffineEquivariantDMStack k 1)
    (V M : StackFiniteLocallyFreeModule (stackActionQuotient GT F.stack F.action).X)
    (h : BigJFixedMovingCap F V M) (χ : ULift.{u} (Fin 1) →₀ ℤ)
    (e : M.carrier ≅ (stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback
        (stackActionQuotientForget GT F.stack F.action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm χ))).carrier) :
    localizedEquivariantChernCap F M 1 =
      localizedEquivariantChowCap F (characterWeightEulerFactor F V 1 χ) := by
  obtain ⟨hV,-,eq⟩ := h χ e
  exact eq.trans (localizedEquivariantChernCap_tensor_line_character F V 1 hV χ)
end HodgeAtoms
