module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

/-!
# The fibre product of two charts is their product in the small étale site
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}

/-- The first projection of the fibre product presheaf of two charts with any
scheme-morphism property. -/
def chartFibreFst {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U₁ U₂ : AlgebraicSpaceEtaleObject X P) : chartFibrePresheaf U₁ U₂ ⟶ U₁.V.obj where
  app T := TypeCat.ofHom fun p => p.fst.as
  naturality T T' u := by
    ext p
    rfl

















end HodgeAtoms.Stack
