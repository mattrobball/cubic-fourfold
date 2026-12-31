module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans
open CategoricalPullback

namespace HodgeAtoms.Stack



set_option backward.isDefEq.respectTransparency false in
/-- The first component determines a comma morphism here because the curve projection is
faithful on each fibre. -/
private theorem universalSectionHom_ext {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    {x y : (tautologicalCurve Y n β).1.obj T} {f g : x ⟶ y}
    (h : f.fst = g.fst) : f = g := by
  apply CategoricalPullback.hom_ext h
  let projection :=
    (Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
      (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app T
  have w : x.iso.hom ≫ projection.toFunctor.map f.snd =
      x.iso.hom ≫ projection.toFunctor.map g.snd := by
    rw [← f.w, ← g.w, h]
  have h' := (cancel_epi x.iso.hom).mp w
  apply ULift.ext
  apply Functor.Elements.hom_ext
  exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T.as.unop.left⟩)).map_injective h'

set_option backward.isDefEq.respectTransparency false in
/-- The marked sections of the tautological curve over the fixed-degree stable-map stack.
For `n = 0`, the indexed family is empty. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections"]
def universalSections (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    Fin n → M.StrongTrans (tautologicalCurve Y n β).1 := by
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
  change Fin n → M.StrongTrans (tautologicalCurve Y n β).1
  intro i
  let sectionApp (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
      M.obj T ⥤ (tautologicalCurve Y n β).1.obj T := by
    let P := degreeStableMapProperty Y n β
    let Q := stableMapObjectProperty Y.structureMap n
    let includeDegree :
        M.obj T ⥤ ((stableMapSlicePseudofunctor Y.structureMap n).comp (catULift.{1})).obj T :=
      (catULift.{1}.map
        ((P.prop T).ιOfLE (P' := Q.prop T) (fun _ h => degreeStableMapProperty_stable h)).toCatHom).toFunctor
    let generalSection := universalSectionFunctor Y.structureMap n i T
    let qT := ((degreeForgetfulMorphism Y n β).app T).toFunctor
    let piT := ((Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
      (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app T).toFunctor
    refine (CatCommSqOver.toFunctorToCategoricalPullback qT piT _).obj
      { fst := 𝟭 _
        snd := includeDegree ⋙ generalSection ⋙ CategoricalPullback.π₂ _ _
        iso := NatIso.ofComponents
          (fun ξ => (generalSection.obj (includeDegree.obj ξ)).iso) ?_ }
    intro ξ η φ
    exact (generalSection.map (includeDegree.map φ)).w
  exact {
    app T := (sectionApp T).toCatHom
    naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
      (fun ξ => by
        let target := ((tautologicalCurve Y n β).1.map f).toFunctor.obj
          ((sectionApp a).obj ξ)
        let markB := MarkedCurveSections.markingFunctor n i b.as.unop.left
        let shrB := ShrinkHoms.functor.{0}
          ((markedCurveFamilies.{0} n).obj ⟨op b.as.unop.left⟩)
        exact CategoricalPullback.mkIso (Iso.refl _)
          (ULiftHom.up.mapIso (markB.mapIso (shrB.mapIso target.iso) ≪≫
            Functor.Elements.isoMk
              (y := (target.snd : MarkedCurveSections.Curve n b.as.unop.left)) (Iso.refl _) (by
              simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
              apply SplitEpi.ext
              apply InducedCategory.hom_ext
              refine SplitEpi.eq_pullback_section _ _ _ ?_ ?_
              · exact pullback.lift_fst _ _ _
              · exact pullback.lift_snd _ _ _))) (by
            change ((degreeForgetfulMorphism Y n β).app b).toFunctor.map (𝟙 _) ≫
                target.iso.hom =
              𝟙 _ ≫ (ShrinkHoms.inverse _).map (shrB.map target.iso.hom ≫ 𝟙 _)
            erw [((degreeForgetfulMorphism Y n β).app b).toFunctor.map_id]
            rw [Category.comp_id]
            erw [shrinkHoms_inverse_map_functor_map]
            simp only [Category.id_comp]))
      (by
        intro ξ ξ' φ
        apply universalSectionHom_ext (Y := Y) (n := n) (β := β) (T := b)
        let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
        change (M.map f).toFunctor.map φ ≫ 𝟙 _ = 𝟙 _ ≫ (M.map f).toFunctor.map φ
        rw [Category.comp_id, Category.id_comp]))
    naturality_naturality := by
      intro a b f g η
      obtain rfl := LocallyDiscrete.eq_of_hom η
      obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
      simp
    naturality_id := by
      intro a
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext ξ
      apply universalSectionHom_ext (Y := Y) (n := n) (β := β) (T := a)
      simp [tautologicalCurve, TauCeti.Stack.twoFiberProduct]
      rfl
    naturality_comp := by
      intro a b c f g
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext ξ
      apply universalSectionHom_ext (Y := Y) (n := n) (β := β) (T := c)
      let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
      let q := degreeForgetfulMorphism Y n β
      let projection := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
      let x : Limits.CategoricalPullback (q.app a).toFunctor (projection.app a).toFunctor :=
        (sectionApp a).obj ξ
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app]
      change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{0, 1} q projection f.as g.as (f.as ≫ g.as) rfl).hom.app x).fst =
        (M.mapComp f g).hom.toNatTrans.app ξ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
          (M.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
      erw [(twoFibreProductMapComp_app.{1, 0} q projection f.as g.as x).1,
        (M.map g).toFunctor.map_id]
      simp only [Category.id_comp, Category.comp_id]
      exact (Category.comp_id ((M.mapComp f g).hom.toNatTrans.app ξ)).symm
  }

end HodgeAtoms.Stack
