module
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_whisker
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_transport_squares
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.struct_triple
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.unit_chart.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation_square
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_section_arrow
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.right_label.api
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct Pseudofunctor.Grothendieck.categoryStruct in
/-- A natural isomorphism of action section diagrams with the torus label induces an isomorphism between the moved and projected marked units whose torsor map is right translation by that label. -/
theorem mixedMarkedUnitTranslation {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let _q := stackActionQuotientForget T X.stack X.action
    let _F := quotientSlice T.X (Over.mk (𝟙 S))
    let _A := (stackActionQuotientAtlasMap T X.stack X.action).left
    let P := stackActionQuotientSlicePresentation T X.stack X.action
    let I := sliceExtensionTotalComparison X.stack.val
    let N := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose
    let _W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let L := trivialTorsorFunctor T
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase),
    let D := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
    let proj := groupSchemeActionProjectionPseudofunctor T.X M
    let point := map proj ⋙ I
    let moved := map act.smul ⋙ I
    let U := actionSectionFunctor X.action X.stack.property.1
    let forgetA := Pseudofunctor.Grothendieck.forget X.action.action
    let labels := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∀ (δ : point.op ⋙ U ≅ moved.op ⋙ U), (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      let t := labels.obj (op (point.obj z).base)
      ∃ h h', forgetA.map (δ.hom.app (op z)) = eqToHom h ≫ (⟨𝟙 (op (point.obj z).base), g⟩ : t ⟶ t) ≫ eqToHom h') →
    ∃ (α : moved ⋙ N.functor ≅ point ⋙ N.functor), (∀ z : D.CoGrothendieck,
      ∃ (g : (point.obj z).base ⟶ T.X) (p : (point.obj z).base.left = z.base),
      g.left = eqToHom p ≫ ((actFst (G := T.X) M.toBase).app ⟨op z.base⟩ |>.toFunctor.obj z.fiber).down.as ∧
      ∃ h : (moved.obj z).base = (point.obj z).base,
        (α.hom.app z).base ≫ eqToHom (Functor.congr_obj N.functor_forget (point.obj z)) =
          eqToHom (Functor.congr_obj N.functor_forget (moved.obj z)) ≫
          L.map (eqToHom h) ≫ trivialTorsorRightTranslation T g) := by
  intro S T M q F A P I
  obtain ⟨Φ,b,hi,hl,hq,lift⟩ := markedSectionChartTransportSquares T X.action X.stack.property.1
  have H := markedUnitChartIso T X.stack X.action Φ b hi (@hl)
    (markedQuotientChartLaw T X.stack X.action Φ b (@hq))
  generalize (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose = N at H ⊢
  intro _ W L act D proj point moved U forgetA labels δ hδ
  refine H.elim fun c hc => ?_
  refine (rightOpWhiskerSquare Φ U N.functor c point moved δ).elim fun α hα => ⟨α, fun z => ?_⟩
  refine (hδ z).elim fun g hg => hg.elim fun p hp => ⟨g,p,hp.1,?_⟩
  exact markedTranslationOfChartSquare T X.stack X.action Φ b N.functor N.functor_forget c hc
    (@lift) (point.obj z) (moved.obj z) (δ.hom.app (op z)) (α.hom.app z) g (hα z) hp.2

end
end HodgeAtoms
