module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf

/-!
# The fibre product presheaf of two charts of a pseudofunctor

For charts `(V₁, v₁)`, `(V₂, v₂)` of a pseudofunctor `X` on schemes, the presheaf of sets
`T ↦ CategoricalPullback (v₁ at T) (v₂ at T)`, with restriction that of the
2-fibre product of `v₁` and `v₂`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}

variable {U₁ U₂ : AlgebraicSpaceEtaleObject X P}




/-- The fibre product presheaf of two charts of `X`: `T ↦ CategoricalPullback`, restricted as in the
2-fibre product of the two chart maps. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_presheaf"]
def chartFibrePresheaf (U₁ U₂ : AlgebraicSpaceEtaleObject X P) : SchemePresheaf.{u} :=
  schemePresheafTwoFibrePresheaf U₁.V.obj U₂.V.obj U₁.v U₂.v

end HodgeAtoms.Stack
