module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison

/-!
# Uniqueness of 2-cells to a scheme

The fibres of the stack of a scheme are discrete, so there is at most one 2-cell between two morphisms to it.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
/-- Two 2-cells between morphisms to a scheme are equal. -/
theorem schemeStack_twoCell_eq {T : Scheme.{u}} (K : SchPseudofunctor.{u}) (x y : K ⟶ Rep T) (μ ν : x ⟶ y) :
    μ = ν := by
  obtain ⟨μ⟩ := μ
  obtain ⟨ν⟩ := ν
  congr 1
  apply Pseudofunctor.StrongTrans.Modification.ext
  funext A
  apply Cat.Hom₂.ext
  ext z
  exact Subsingleton.elim (α := ((((x.app A).toFunctor.obj z).down : Discrete (A.as.unop ⟶ T)) ⟶
    (((y.app A).toFunctor.obj z).down : Discrete (A.as.unop ⟶ T)))) _ _

end HodgeAtoms.Stack
