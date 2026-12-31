module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions

/-!
An affine good quotient for a group scheme action over an arbitrary base scheme `S`.
The quotient is specified by its target and morphism in schemes over `S`; the invariant
sheaf comparison is the shared `invariantFunctions` comparison morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

@[blueprint "def.affine_good_quotient_gm.affine_good_quotient"]
def affineGoodQuotient
    {S : Scheme.{u}}
    (G : Over S) [GrpObj G]
    (Y Q : Over S)
    (act : ModObj G Y)
    (q : Y ⟶ Q)
    (hq : act.smul ≫ q = snd G Y ≫ q) : Prop :=
  IsAffineHom q.left ∧ Surjective q.left ∧
    IsIso (invariantFunctions Y.hom Q.hom act q hq).2.1

end HodgeAtoms
