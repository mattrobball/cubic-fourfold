module
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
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
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison stackActionQuotientForget
open Pseudofunctor.CoGrothendieck (map)
/-- A marked neutral cell supplies a presentation of the quotient unit
with the pointed restrictions and the neutral cell equation. -/
theorem mixedNeutralPresentation {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n)
      (_ : HasMarkedNeutralCell X n E β),
    ∃ (N : StrictLiftData ((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T X.action)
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
            (s x) (s y) h).val = (i y).hom ≫ T₁.map f.op ≫ (i x).inv) ∧
    (∃ (eK : map A ⋙ W ≅ I ⋙ N.functor)
      (eQ : map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _),
      (∀ x, ∃ h, (totalProj F).map (eQ.hom.app x) = eqToHom h) ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (I.obj x).base = (schemeStackTotalFunctor S).obj ((map M.toBase).obj x),
          eQ.inv.app ((map A).obj x) ≫
            (sliceExtensionTotalComparison F).map (totalModificationComponent β x).hom ≫
            E.hom.app ((map M.toBase).obj x) =
              (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj N.functor_forget (I.obj x)) ≫ L.map (eqToHom h))) := by
  intro S T M q F A n E β
  unfold HasMarkedNeutralCell
  have H := mixedUnitRestrictions (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action
  with_unfolding_all generalize (stackActionQuotient_unit_marked_exists
    (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).choose_spec.2.choose = N at H ⊢
  exact fun h => ⟨N, H, h⟩

end HodgeAtoms
