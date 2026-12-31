module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison
import all HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

/-- Unfolding equation for `IsStrictCoherentActionComparison`. -/
theorem IsStrictCoherentActionComparison_def {S : Scheme.{u}} {T : Grp (Over S)}
    {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (actStrict : StrictSliceGroupAction T X.val)
    (actSmul : StackInGroupoids.Hom
      (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor)
        (G := (OnBase X).X.toSchPseudofunctor))
      (coherentActionMorphism A).left actSmul) :
    IsStrictCoherentActionComparison A actStrict actSmul θ ↔
      ∀ (V : Scheme.{u})
        (z : (groupSchemeActionProduct T.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩),
        let inc := CoGrothendieck.ι (OnBase X).X.toSchPseudofunctor V
        let total := sliceExtensionTotalComparison X.val
        let y := total.obj (inc.obj
          (((groupSchemeActionProjectionPseudofunctor T.X (OnBase X)).app ⟨op V⟩).toFunctor.obj z))
        let t := sliceExtensionActionGroupPoint X.property.1 X.property.2 V z
        let actFun := ((actStrict.fiberAction_V y.base ▸ (actStrict.fiberAction y.base).ρ t).asHom).toFunctor
        HEq (total.map (inc.map ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z)))
          ((CoGrothendieck.ι X.val y.base).map
            (actFun.map ((X.val.mapId ⟨op y.base⟩).hom.toNatTrans.app y.fiber))) := by
  rfl

end HodgeAtoms
