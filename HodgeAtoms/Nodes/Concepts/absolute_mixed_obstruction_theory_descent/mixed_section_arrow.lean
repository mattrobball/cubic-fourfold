module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_arrow
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

/-- For a realized torus action the section diagrams of the projected and moved objects are naturally isomorphic in the action category, over the given torus label. -/
theorem mixedActionSectionArrow {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    let I := sliceExtensionTotalComparison X.stack.val
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (_ : DmActionRealizesCoherentAction (X := X.stack) act X.action),
    let D := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
    let proj := groupSchemeActionProjectionPseudofunctor T.X M
    let point := map proj ⋙ I
    let moved := map act.smul ⋙ I
    let U := actionSectionFunctor X.action X.stack.property.1
    let forgetA := Pseudofunctor.Grothendieck.forget X.action.action
    let labels := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∃ (δ : point.op ⋙ U ≅ moved.op ⋙ U), (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      let t := labels.obj (op (point.obj z).base)
      ∃ h h', forgetA.map (δ.hom.app (op z)) = eqToHom h ≫ (⟨𝟙 (op (point.obj z).base), g⟩ : t ⟶ t) ≫ eqToHom h') := by
  intro S T M q F A I act h D proj point moved U forgetA labels
  obtain ⟨e₁,e₂,h₁,h₂,i₁,i₂,u,hu,hv,hg⟩ :=
    (dmActionRealizesCoherentAction_iff (X := X.stack) act X.action).mp h
  let g (z : D.CoGrothendieck) :=
    sliceExtensionActionGroupPoint (T := T) X.stack.property.1 X.stack.property.2 z.base z.fiber
  obtain ⟨δ,hδ⟩ := mixedLabelledTransport X.action X.stack.property.1
    (point ⋙ Pseudofunctor.CoGrothendieck.forget X.stack.val)
    point moved e₁ e₂ h₁ h₂ i₁ i₂ u hu hv g hg
  refine ⟨δ,fun z => ⟨g z, z.fiber.snd.2, rfl, hδ z⟩⟩

end HodgeAtoms
