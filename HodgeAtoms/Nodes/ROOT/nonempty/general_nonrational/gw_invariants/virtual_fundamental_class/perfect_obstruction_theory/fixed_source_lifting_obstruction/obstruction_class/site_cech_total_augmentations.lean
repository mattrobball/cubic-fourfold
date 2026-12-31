module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.instAdditiveSheafAddCommGrpCatΓ_hodgeAtoms_1
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms

universe w v u

set_option quotPrecheck false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

variable [HasFiniteProducts (WithTerminal C)] {ι : Type w}

/-- In bidegree `(p, q)`, with `p` horizontal and `q` vertical, the total complex
has horizontal sign 1 and vertical sign `(-1)^p`. -/
local instance instTensorSignsNatUp_hodgeAtoms : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := ComplexShape.instTensorSignsNatDown.ε'
  rel_add p q r hpq := (ComplexShape.down ℕ).rel_add (p := q) (q := p) hpq r
  add_rel p q r hpq := (ComplexShape.down ℕ).add_rel r (p := q) (q := p) hpq
  ε'_succ p q hpq := by
    have h := (ComplexShape.down ℕ).ε_succ (p := q) (q := p) hpq
    simpa only [neg_neg] using (congrArg Neg.neg h).symm

/-- The first-quadrant total complex has degree `p + q`, horizontal sign 1,
and vertical sign `(-1)^p` in bidegree `(p, q)`. -/
@[blueprint "HodgeAtoms.siteCechTotalComplexShape", instance_reducible]
def siteCechTotalComplexShape :
    TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  @ComplexShape.instTotalComplexShape ℕ _ (ComplexShape.up ℕ) instTensorSignsNatUp_hodgeAtoms






end HodgeAtoms
