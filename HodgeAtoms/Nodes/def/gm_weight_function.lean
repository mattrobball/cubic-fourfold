module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.DiagonalizableGroup

namespace HodgeAtoms

universe u

/-- A function `a` on a `K`-scheme `V` with an action of the multiplicative group has weight `d`
when `a (t • v) = t ^ d * a v` for all points `t` of the group and `v` of `V` with values in a
commutative `K`-algebra. -/
@[blueprint "def.gm_weight_function"]
def IsWeightFunction (K : Type u) [Field K] (V : Over (Spec (CommRingCat.of K)))
    [ModObj (multiplicativeGroupScheme K).X V] (d : ℤ) (a : Γ(V.left, ⊤)) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra K C]
    (t : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶
      (multiplicativeGroupScheme K).X)
    (v : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of K)) ⟶ V) (c : C),
    v.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c →
      (t • v).left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (((multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C) t ^ d : Cˣ) : C) * c)

end HodgeAtoms
