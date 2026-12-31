module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_unit.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.vertical_diagram
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- Pointed restriction over an identification of test objects is vertical. -/
theorem mixedRestrictionVertical {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y : StackActionQuotientTotal G A} (a : x ⟶ y)
    {X Y : Over S} (i : X ⟶ Y)
    (s : X ⟶ ((torsorTotalSpace G).obj x.base).X)
    (t : Y ⟶ ((torsorTotalSpace G).obj y.base).X)
    (ha : i ≫ t = s ≫ ((torsorTotalSpace G).map a.base).hom)
    (hi : ∃ h, i = eqToHom h) :
    ∃ h, (pointedQuotientEvaluationRestriction G A hF a i s t ha).val.base = eqToHom h := by
  obtain ⟨e, he⟩ := hi
  subst Y
  rw [(pointedQuotientEvaluationRestriction G A hF a i s t ha).property.2.1]
  subst i
  rw [eqToHom_refl, op_id, (yonedaGrp.obj G).singleObjSection.toFunctor.map_id]
  exact eqToHom_comp_of ⟨_, rfl⟩ (eqToHom_comp_of ⟨rfl, rfl⟩ ⟨_, rfl⟩)

/-- For two diagrams marked on all arrows by pointed evaluation, a comparison
of quotient diagrams preserving the sections lifts to the underlying diagrams. -/
theorem mixedPointedDiagramIso {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (T U : D ⥤ F.CoGrothendieck)
    (g : T ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ U ⋙ Pseudofunctor.CoGrothendieck.forget F)
    (hg : ∀ x, ∃ h, g.hom.app x = eqToHom h)
    (Y W : D ⥤ StackActionQuotientTotal G A)
    (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
    (t : ∀ x, (W.obj x).base.base ⟶ ((torsorTotalSpace G).obj (W.obj x).base).X) :
    let J := actionSectionFunctor A hF
    ∀ (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ J.obj (op (T.obj x)))
      (j : ∀ x, (W.obj x).fiber.val.obj (unitLabel (t x)) ≅ J.obj (op (U.obj x))),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) →
      (∀ x, ∃ h, (j x).inv.base = eqToHom h) →
      (∀ {x y} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A hF (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ J.map (T.map f).op ≫ (i x).inv) →
      (∀ {x y} (f : x ⟶ y),
        ∃ h : (W.map f).base.base ≫ t y = t x ≫ ((torsorTotalSpace G).map (W.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A hF (W.map f) (W.map f).base.base
            (t x) (t y) h).val = (j y).hom ≫ J.map (U.map f).op ≫ (j x).inv) →
      ∀ (α : Y ⟶ W),
      (∀ x, ∃ h, (α.app x).base.base = eqToHom h) →
      (∀ x, (α.app x).base.base ≫ t x = s x ≫ ((torsorTotalSpace G).map (α.app x).base).hom) →
      ∃ l : T ≅ U, ∀ x, (l.hom.app x).base = g.hom.app x := by
  intro J i j hi hj ni nj α hα hc
  let k := fun x => (pointedQuotientEvaluationRestriction G A hF (α.app x)
    (α.app x).base.base (s x) (t x) (hc x)).val
  refine mixedDiagramVerticalIso A hF T U g hg (fun x => (j x).inv ≫ k x ≫ (i x).hom) ?_ ?_
  · intro x
    exact eqToHom_comp_of (hj x) (eqToHom_comp_of
      (mixedRestrictionVertical G A hF (α.app x) _ _ _ (hc x) (hα x)) (hi x))
  · intro x y f
    obtain ⟨h, h₁⟩ := ni f
    obtain ⟨h', h₂⟩ := nj f
    have eq := mixedPointedSquare G A hF (Y.map f) (α.app y) (α.app x) (W.map f)
      _ _ _ _ _ _ _ _ h (hc y) (hc x) h' (α.naturality f)
      (congrArg (fun r => r.base.base) (α.naturality f))
    rw [h₁, h₂] at eq
    have e := congrArg (fun m => (j y).inv ≫ m ≫ (i x).hom) eq
    simpa only [k, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using e
end HodgeAtoms.Stack
