module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_smooth_atlas

/-!
# 2-fibre products of algebraic stacks are algebraic

The Stacks Project, Algebraic Stacks, Section 94.14 (2-Fibre products of algebraic stacks),
Lemma 94.14.2 (Tag 04TF), https://stacks.math.columbia.edu/tag/04TF: with `S` a scheme in
`Sch_fppf`, `Z` a stack in groupoids over `(Sch/S)_fppf` with representable diagonal, and `X`, `Y`
algebraic over `S`, the 2-fibre product `X x_Z Y` is an algebraic stack. This file is the special case
over all schemes of a universe `u` with no base, where `X`, `Y`, `Z` are all algebraic (hence `Y` has
representable diagonal), proved by the same route: the `Isom`-sheaf cartesian square gives a
representable diagonal, and a smooth atlas of `U x_Y W` over smooth atlases `U -> X`, `W -> Z` gives a
smooth surjective atlas.

New-layer restatement (all schemes of a universe `u`, no base) of the old node
`…stack_two_fibre_products.artin_stack` (stated there for Artin stacks on schemes over `Spec ℂ`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `X`, `Y`, `Z` are algebraic stacks and `f : X ⟶ Y`, `g : Z ⟶ Y` are morphisms of stacks,
the 2-fibre product stack `twoFibreProductStack f g` is an algebraic stack. -/
@[blueprint "def.stack_layer.users.normal_cone.artin_stack"]
theorem twoFibreProduct_isAlgebraicStack {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z) :
    IsAlgebraicStack (twoFibreProductStack f g) :=
  ⟨twoFibreProduct_diagonal_representable f g hX hY hZ,
    twoFibreProduct_nonempty_smoothAtlas f g hX hY hZ⟩

end HodgeAtoms.Stack
