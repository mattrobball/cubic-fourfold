module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_cancel
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart_restrictions
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction
  coherentActionUnitLabelledDiagram pointedQuotientEvaluationFunctor

/-- A diagram presented by the marked quotient unit is the diagram of
evaluations at the corresponding section, over the given test marking. -/
theorem mixedPointedChartOfUnit {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {D : Type*} [Category* D] (T : D ⥤ X.val.CoGrothendieck)
    (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G),
    (let Y := Φ
    let T := actionSectionFunctor A X.property.1
    let σ := trivialTorsorPointedFamily G
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj hΦ x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace G).map
        (eqToHom (Functor.congr_obj hΦ x).symm)).hom) ∧
      ∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T.map f.op ≫ (i x).inv) →
    ∀ (t : B ⟶ E)
      (g : T ⋙ Pseudofunctor.CoGrothendieck.forget X.val ≅ B)
      (_ : ∀ x, ∃ h, g.hom.app x = eqToHom h)
      (α : T ⋙ Φ ⟶ W)
      (_ : ∀ x, ∃ h, (α.app x).base.base = eqToHom h)
      (_ : ∀ x, let ν := eqToHom (Functor.congr_obj hΦ (T.obj x)).symm ≫ (α.app x).base
        ν.base ≫ t.app x = (trivialTorsorPointedFamily G).sec (T.obj x).base ≫
          ((torsorTotalSpace G).map ν).hom),
    let e := pointedQuotientEvaluationFunctor G A X.property.1 W t
    let U := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
    ∃ j : T ≅ U.val, ∀ x, (j.hom.app x).base ≫ eqToHom (Functor.congr_obj U.property x) = g.hom.app x := by
  intro H R B E Φ hΦ pres t g hg α ha hν e U
  obtain ⟨s, i, hi, hs, ni⟩ := pres
  have hc (x) : (α.app x).base.base ≫ t.app x =
      s (T.obj x) ≫ ((torsorTotalSpace G).map (α.app x).base).hom := by
    exact mixedPointedChartCancel G (Functor.congr_obj hΦ (T.obj x)).symm
      (α.app x).base ((trivialTorsorPointedFamily G).sec (T.obj x).base)
      (s (T.obj x)) (t.app x) (hs (T.obj x)) (hν x)
  exact mixedAbstractPointedChart G X A T W (T ⋙ Φ)
    (fun x => s (T.obj x)) (fun x => i (T.obj x)) (fun x => hi (T.obj x))
    (fun f => ni (T.map f)) t g hg α ha hc
end HodgeAtoms.Stack
