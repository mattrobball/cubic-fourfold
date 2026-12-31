module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option hygiene false in
local notation "Fibre(" T ")" => Pseudofunctor.CoGrothendieck ((ι X T).op.toPseudofunctor.comp P)

/-- Let `g : S₁ ⟶ S₀` and `h : S₂ ⟶ S₁`, and let `k : e ⟶ e'` lie in the total fibre
over `S₀`. The two composites in the naturality square of the canonical comparison
`totalStackMapCompHom P g h`, from restriction along `h ≫ g` (the composite `g ∘ h`) to restriction first along `g`
and then along `h`, have equal base components. -/
@[blueprint "total_stack_comparison_comp_natural_base"]
theorem totalStack_comparison_comp_natural_base :
    ∀ {S₂ S₁ S₀ : C} (g : S₁ ⟶ S₀) (h : S₂ ⟶ S₁)
    {e e' : Fibre(S₀)} (k : e ⟶ e'),
      ((totalStackMap P (h ≫ g)).map k ≫ totalStackMapCompHom P g h e').base =
        (totalStackMapCompHom P g h e ≫
          (totalStackMap P h).map ((totalStackMap P g).map k)).base := by
  intro S₂ S₁ S₀ g h e e' k
  cases k
  simp [totalStackMap, totalStackMapCompHom_eq, totalStackMapHom, totalStackMapObj]

end HodgeAtoms.Stack
