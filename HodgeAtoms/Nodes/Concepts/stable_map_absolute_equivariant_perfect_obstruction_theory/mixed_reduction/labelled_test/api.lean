module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labelled_cell
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_test
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_square_parameter
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_unit.api
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison stackActionQuotientForget
/-- The labelled atlas chart satisfies the universal section test for the given projection. -/
theorem mixedAtlasSectionOfUnit {r : ℕ}
    (X : AffineEquivariantDMStack ℂ r) :
    let S := Spec (CommRingCat.of ℂ)
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r i X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
      (N : StrictLiftData ((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T X.action)
        (Pseudofunctor.CoGrothendieck.forget X.stack.val ⋙ trivialTorsorFunctor T)),
    let Pr := stackActionQuotientSlicePresentation T X.stack X.action
    let W := sliceExtensionTotalComparison Pr.1 ⋙ Pr.2.val.functor
    let I := sliceExtensionTotalComparison X.stack.val
    let L := trivialTorsorFunctor T
    (let Y := N.functor
    let T₁ := actionSectionFunctor X.action X.stack.property.1
    let σ := trivialTorsorPointedFamily T
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace T).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T₁.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj N.functor_forget x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace T).map
        (eqToHom (Functor.congr_obj N.functor_forget x).symm)).hom) ∧
      ∀ {x y : X.stack.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace T).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction T X.action X.stack.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T₁.map f.op ≫ (i x).inv) →
    (∃ (eK : map A ⋙ W ≅ I ⋙ N.functor)
      (eQ : map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _),
      (∀ x, ∃ h, (totalProj F).map (eQ.hom.app x) = eqToHom h) ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (I.obj x).base = (schemeStackTotalFunctor S).obj ((map M.toBase).obj x),
          eQ.inv.app ((map A).obj x) ≫
            (sliceExtensionTotalComparison F).map (totalModificationComponent β x).hom ≫
            E.hom.app ((map M.toBase).obj x) =
              (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj N.functor_forget (I.obj x)) ≫ L.map (eqToHom h))) →
    ∀ (_ : HasMarkedAtlasSection X a p e sqAtlas n E β)
      (R₀ : (P.X.toSchPseudofunctor ⟶ sliceExtension X.stack.val) → Prop),
      let a₀ : EdidinGrahamStablePair (K := ℂ) r 1 0 :=
        ⟨a.codim, by omega, a.pair, a.classifying, a.classifies⟩
      goodPairSectionTest a₀ X.stack X.action R₀ → R₀ p := by
  intro S T M q F A i a P U z u t cover p e sqAtlas n E β N Pr W I L pres hm hs R₀ a₀ ht
  refine hm.elim fun eK h => h.elim fun eQ hq => ?_
  refine hs.elim fun ε h => h.elim fun hε h => h.elim fun hf h => h.elim fun hst h =>
    h.elim fun H hcell => ?_
  refine (mixedParameterOfMarkedSquare T n E a.pair.quotient U ε hf hst a.classifying.left H
    cover u z (a.toQuotient q).left q.left A M.toBase p β
    (twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left))
    (twoFibreProductComm.{0, 1} q.left a.classifying.left) sqAtlas e hcell I
    (Pseudofunctor.CoGrothendieck.forget X.stack.val) W
    (Pseudofunctor.CoGrothendieck.forget _) N.functor N.functor_forget eK eQ hq.1 hq.2).elim
      fun ρ hr => ?_
  exact hr.2.elim fun α hα => mixedUnitChartFromCone a₀ X.stack X.action R₀ ht
    N.functor N.functor_forget pres p ε hε ρ hr.1 α hα

end HodgeAtoms
