module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
-- Torus terms are written out in full, as in `IsMovingEulerCorrection`:
-- a universe level inside a local notation is not elaborated here.

/-- Euler correction for the given restricted descent on the trivial fixed
action, pulled back to a quotient along the specified map to that stack. -/
@[blueprint "restricted_moving_euler_correction"]
def RestrictedMovingEulerCorrection {k : Type u} [Field k] (r : ℕ) {S : Scheme.{u}}
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (OnBase F))
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (X : AffineEquivariantDMStack k r)
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow X) : Prop :=
  ∃ V, IsMovingEulerCorrection (k := k) (desc := desc) r F hF.1 E V X π y x

end HodgeAtoms
