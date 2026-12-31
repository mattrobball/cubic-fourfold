module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_unit_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_assembly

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

@[blueprint "torus_weight_chart_counit"]
theorem torusWeight_chartCounit {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (U : AffineEtaleChart YOver.X)
      (s : H.val.obj (op U.object))
      (v : Multiplicative (TauCeti.SplitTorus.characterGroup (Fin r)) →₀ H.val.obj (op U.object)),
      (∀ χ, v (Multiplicative.ofAdd χ) =
        ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s) →
      (v.sum fun _ w => w) = s := by
  intro T YOver hTY hTTY RY act H hH lin U s v hv
  exact torusWeight_chartCounit_of_unitPullback_eq_id r Y hY H hH lin U s v hv
    (torusWeight_unitPullback (splitTorusOver S (ULift.{u} (Fin r))) Y hY H lin)

end HodgeAtoms
