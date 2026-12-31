module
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

/-- A diagram presented by a pointed quotient is the diagram of
evaluations at the corresponding section, over the given test marking. -/
theorem mixedAbstractPointedChart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {D : Type*} [Category* D] (T : D ⥤ X.val.CoGrothendieck)
    (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (Y : D ⥤ StackActionQuotientTotal G A)
      (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅
        (actionSectionFunctor A X.property.1).obj (op (T.obj x)))
      (_hi : ∀ x, ∃ h, (i x).hom.base = eqToHom h)
      (_ni : ∀ {x y} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ (actionSectionFunctor A X.property.1).map (T.map f).op ≫ (i x).inv)
      (t : B ⟶ E)
      (g : T ⋙ Pseudofunctor.CoGrothendieck.forget X.val ≅ B)
      (_ : ∀ x, ∃ h, g.hom.app x = eqToHom h)
      (α : Y ⟶ W)
      (_ : ∀ x, ∃ h, (α.app x).base.base = eqToHom h)
      (_ : ∀ x, (α.app x).base.base ≫ t.app x = s x ≫ ((torsorTotalSpace G).map (α.app x).base).hom),
    let e := pointedQuotientEvaluationFunctor G A X.property.1 W t
    let U := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
    ∃ j : T ≅ U.val, ∀ x, (j.hom.app x).base ≫ eqToHom (Functor.congr_obj U.property x) = g.hom.app x := by
  intro H R B E Y s i hi ni t g hg α ha hc e U
  obtain ⟨j, hj, nj⟩ := mixedPointedChartRestrictions G A X.property.1 W t
  let g' := g ≪≫ (eqToIso U.property).symm
  have hg' (x) : ∃ h, g'.hom.app x = eqToHom h :=
    eqToHom_comp_of (hg x) ⟨_, eqToHom_app U.property.symm x⟩
  obtain ⟨l, hl⟩ := mixedPointedDiagramIso G A X.property.1 T U.val g' hg'
    Y W s t.app i j hi hj (fun f => ni f) (fun f => nj f) α ha hc
  refine ⟨l, fun x => ?_⟩
  rw [hl]
  change (g.hom.app x ≫ (eqToHom U.property.symm).app x) ≫ _ = _
  rw [eqToHom_app, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
end HodgeAtoms.Stack
