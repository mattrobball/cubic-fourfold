module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Equalizer

/-!
# Scheme-theoretic reduction for quasi-compactness of the Isom space of `[P/G]`

After trivialising the two torsors over a scheme `T`, the relative isomorphism
space is controlled by two equalizers of schemes: the equalizer of the two
maps `x, y : Q ⟶ P` over a common base map `p : P ⟶ S` (the action/target
condition), and the equalizer of the two base maps `a, b : T ⟶ S`.  Each
equalizer inclusion is a pullback of a (relative, resp. absolute) diagonal,
hence quasi-compact when the relevant diagonal is; composing with a
quasi-compact `q` gives quasi-compactness of the composite to `T`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Relative case: the equalizer inclusion of `x, y : Q ⟶ P` over a common
base map `p : P ⟶ S` is quasi-compact when `p` is quasi-separated. -/
theorem quasiCompact_equalizer_incl_of_quasiSeparated {S P Q : Scheme.{u}} (p : P ⟶ S)
    [QuasiSeparated p] {x y : Q ⟶ P} (h : x ≫ p = y ≫ p) :
    QuasiCompact (equalizer.ι x y) := by
  have hpb := isPullback_equalizer_diagonal p h
  haveI : QuasiCompact (pullback.diagonal p) := QuasiSeparated.quasiCompact_diagonal
  have heq : equalizer.ι x y =
      hpb.isoPullback.hom ≫ pullback.fst (pullback.lift x y h) (pullback.diagonal p) :=
    hpb.isoPullback_hom_fst.symm
  rw [heq]
  infer_instance

/-- The scheme-theoretic reduction after trivialising the two torsors: given
`a, b : T ⟶ S` with `S` quasi-separated, `p : P ⟶ S` quasi-separated,
`q : Q ⟶ equalizer a b` quasi-compact, and `x, y : Q ⟶ P` with
`x ≫ p = y ≫ p`, the composite
`equalizer.ι x y ≫ q ≫ equalizer.ι a b` is quasi-compact. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.equalizer_qc_reduction"]
theorem isom_qc_scheme_reduction {S T P Q : Scheme.{u}} [QuasiSeparatedSpace S]
    {p : P ⟶ S} [QuasiSeparated p] {a b : T ⟶ S}
    {q : Q ⟶ equalizer a b} [QuasiCompact q] {x y : Q ⟶ P} (h : x ≫ p = y ≫ p) :
    QuasiCompact (equalizer.ι x y ≫ q ≫ equalizer.ι a b) := by
  haveI : QuasiCompact (equalizer.ι x y) :=
    quasiCompact_equalizer_incl_of_quasiSeparated p h
  haveI : QuasiCompact (equalizer.ι a b) := inferInstance
  infer_instance

end HodgeAtoms.Stack
