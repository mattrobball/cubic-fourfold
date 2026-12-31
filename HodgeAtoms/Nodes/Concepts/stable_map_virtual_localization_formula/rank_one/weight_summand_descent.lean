module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.retract_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_equivariance

/-!
# Descent of a weight summand
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Each weight summand of an equivariant complex on a stack with trivial action has a descent for
which its inclusion is equivariant. -/
theorem exists_weightSummandDescent {S : Scheme.{0}} (r : ℕ) (Y : FppfSliceStack S)
    (hY : IsDeligneMumford (OnBase Y).X)
    (K : DerivedCategory (DifferentialStackModules (OnBase Y).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{0} (Fin r))).X
      hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford _ (OnBase Y) hY)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford _ (OnBase Y) hY)
      (smallEtaleHasDerivedCategory _))
    (W : SplitTorusWeightSummandsObjData r Y hY K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ∃ d : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{0} (Fin r))).X
      hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin r))) Y) (W.summand χ)
      (groupSchemeActionProduct_isDeligneMumford _ (OnBase Y) hY)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford _ (OnBase Y) hY)
      (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hY
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin r))) Y) d desc (W.split χ).i := by
  exact equivariantDescentOfEquivariantRetract hY _ desc
    (derivedWeightProjector r Y hY K desc χ) (derivedWeightProjector_isEquivariant r Y hY desc χ)
    (W.split χ).i (W.split χ).r (W.split χ).retract (W.split_r_i χ)

end HodgeAtoms
