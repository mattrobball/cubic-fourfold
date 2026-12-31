module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_comparison
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_functor
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction
  coherentActionUnitLabelledDiagram pointedQuotientEvaluationFunctor

/-- The diagram given by evaluation at a section has the specified restrictions on all arrows. -/
theorem mixedPointedChartRestrictions {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let J := actionSectionFunctor A hF
    ∀ t : B ⟶ E,
    let e := pointedQuotientEvaluationFunctor G A hF W t
    let U := (coherentActionUnitLabelledDiagram A hF B e.val e.property.1).val
    ∃ j : ∀ x, (W.obj x).fiber.val.obj (unitLabel (t.app x)) ≅ J.obj (op (U.obj x)),
      (∀ x, ∃ h, (j x).inv.base = eqToHom h) ∧
      ∀ {x y} (f : x ⟶ y),
        ∃ h : (W.map f).base.base ≫ t.app y = t.app x ≫ ((torsorTotalSpace G).map (W.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A hF (W.map f) (W.map f).base.base
            (t.app x) (t.app y) h).val = (j y).hom ≫ J.map (U.map f).op ≫ (j x).inv := by
  intro H R B E J t e U
  have hu : U.op ⋙ J = e.val := unitLabelledDiagram_actionSection A hF B e.val e.property.1
  have he (x) : J.obj (op (U.obj x)) = (W.obj x).fiber.val.obj (unitLabel (t.app x)) :=
    (CategoryTheory.Functor.congr_obj hu (op x)).trans (e.property.2.1 x)
  refine ⟨fun x => eqToIso (he x).symm, ?_, ?_⟩
  · intro x
    exact ⟨_, eqToHom_map (Pseudofunctor.Grothendieck.forget A.action) (he x)⟩
  · intro x y f
    refine ⟨t.naturality f, ?_⟩
    have ht : HEq (J.map (U.map f).op)
        (pointedQuotientEvaluationRestriction G A hF (W.map f) (B.map f)
          (t.app x) (t.app y) (t.naturality f)).val :=
      (CategoryTheory.Functor.congr_hom hu f.op ▸ by
        exact HEq.trans (eqToHom_comp_heq _ _) (HEq.trans (comp_eqToHom_heq _ _) (e.property.2.2 f)))
    exact eq_of_heq (ht.symm.trans ((eqToHom_comp_heq _ (he y).symm).trans
      (comp_eqToHom_heq (J.map (U.map f).op) (he x))).symm)
end HodgeAtoms.Stack
