module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

@[blueprint "torus_weight_unit_pullback"]
theorem torusWeight_unitPullback {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
      (dmModulePullback act.unitMap hTY hY).map
        (lin.lin.hom ≫
          (dmModulePullbackCongr hY hTY (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H) = 𝟙 _ := by
  intro YOver hTY hTTY act H lin
  exact twoTermUnitLaw_pullback_eq_id S T.X hY act hTY lin.lin lin.unit
    (trivialDmStackGroupAction_smul_eq_proj T Y)

end HodgeAtoms
