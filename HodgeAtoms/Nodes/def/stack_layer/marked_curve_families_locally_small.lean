module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_locally_small
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies

/-!
# The fibres of the pseudofunctor of marked curve families are locally small

Each fibre of `markedCurveFamilies n` is the groupoid of genus-zero `n`-marked prestable curve
families over a scheme and their isomorphisms; its morphism sets inject into morphism sets of the
locally `u`-small category `MarkedCurveFamily T n`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

/-- For every natural number `n` and every scheme `T` of universe `u`, the fibre of
`markedCurveFamilies n` over `T` (the groupoid of genus-zero `n`-marked prestable curve families
over `T` and their isomorphisms) is locally `u`-small. -/
@[blueprint "def.stack_layer.marked_curve_families_locally_small"]
instance markedCurveFamilies.locallySmall (n : ℕ) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    LocallySmall.{u} ((markedCurveFamilies.{u} n).obj T) where
  hom_small X Y := by
    refine small_of_injective
      (f := fun φ : X ⟶ Y => (φ.hom.iso.hom : X.obj.of ⟶ Y.obj.of)) ?_
    intro φ ψ e
    exact InducedCategory.hom_ext (CoreHom.ext (Iso.ext e))

end Stack

end HodgeAtoms
