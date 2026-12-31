module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism
public import TauCeti.CategoryTheory.Comma.Over

/-!
# The universal target morphism on the tautological curve

For a smooth projective complex variety `Y`, `n` markings and a curve class `β`, the
tautological curve `U` is the 2-fibre product of the degree-`β` forgetful morphism with the
universal-curve projection. Its object over a complex scheme `S` is a comma triple
`(ξ, (η, t), α)`: a stable map `ξ`, a marked curve with an extra section `t`, and an
isomorphism `α` of the forgotten curve of `ξ` with that marked curve.

The universal target morphism sends the triple to the `S`-point of `Y` given by
`f_ξ ∘ α⁻¹ ∘ t`, where `f_ξ` is the target map of `ξ`. The codomain is the scheme stack
`h_Y`, whose fibres are discrete, so a morphism of triples is sent to the equality of these
points.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory


set_option backward.isDefEq.respectTransparency false in
/-- On a comma object `(ξ, (η, t), α)`, the `S`-point `f_ξ ∘ α⁻¹ ∘ t` of `Y`. -/
def universalTargetMorphismApp (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    (tautologicalCurve Y n β).1.obj T ⟶ (universalTargetCodomain Y).obj T :=
  Functor.toCatHom
    { obj := fun x =>
        let ξ := x.fst.obj.of.obj
        let t := x.snd.val
        let αinv := x.iso.inv.hom.iso.hom
        let e := αinv.1.left.hom
        let σ := yoneda.preimage (t.section_.hom ≫ e)
        let fξ := ξ.map ≫ pullback.fst Y.structureMap T.as.unop.hom
        ⟨⟨σ ≫ fξ⟩⟩
      map := fun {a b} φ => ⟨⟨by
        let qT := ((degreeForgetfulMorphism Y n β).app T).toFunctor
        let piT :=
          ((Pseudofunctor.StrongTrans.vcomp
              (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ))))
              (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app T).toFunctor
        let curveHom := φ.fst.down.hom.iso.hom.hom.curve.hom
        suffices
            yoneda.preimage (a.snd.val.section_.hom ≫ a.iso.inv.hom.iso.hom.1.left.hom) ≫
              a.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.as.unop.hom =
            yoneda.preimage (b.snd.val.section_.hom ≫ b.iso.inv.hom.iso.hom.1.left.hom) ≫
              b.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.as.unop.hom by
          exact this
        apply yoneda.map_injective
        simp only [yoneda.map_comp, yoneda.map_preimage]
        have hp := φ.fst.down.hom.iso.hom.hom.hom_comp_map
        have hp' : curveHom ≫ b.fst.obj.of.obj.map = a.fst.obj.of.obj.map := hp
        rw [← hp']
        simp only [yoneda.map_comp, Category.assoc]
        have hq : (qT.map φ.fst).hom.iso.hom.1.left.hom = yoneda.map curveHom := rfl
        have hw := φ.w'
        have hL : ((piT.map φ.snd ≫ b.iso.inv).hom.iso.hom).1.left.hom =
            (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ b.iso.inv.hom.iso.hom.1.left.hom := by
          have hc : ((piT.map φ.snd ≫ b.iso.inv).hom.iso.hom).1.left.hom =
              ((piT.map φ.snd).hom.iso.hom ≫ b.iso.inv.hom.iso.hom).1.left.hom := rfl
          rw [hc, MarkedCurveFamily.comp_left_hom]
        have hR : ((a.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
            a.iso.inv.hom.iso.hom.1.left.hom ≫ (qT.map φ.fst).hom.iso.hom.1.left.hom := by
          have hc : ((a.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
              (a.iso.inv.hom.iso.hom ≫ (qT.map φ.fst).hom.iso.hom).1.left.hom := rfl
          rw [hc, MarkedCurveFamily.comp_left_hom]
        have hw' : (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ b.iso.inv.hom.iso.hom.1.left.hom =
            a.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map curveHom := by
          rw [← hL, ← hq, ← hR, hw]
        have hval := φ.snd.down.map_val
        have hsec0 :
            (ULiftHom.objDown b.snd).val.section_.hom =
              (ULiftHom.objDown a.snd).val.section_.hom ≫
                (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom := by
          simpa [MarkedCurveSections.sections] using
            (congrArg (fun s => s.section_.hom) hval).symm
        have hsec : b.snd.val.section_.hom =
            a.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom := hsec0
        have hfam : (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom =
            (piT.map φ.snd).hom.iso.hom.1.left.hom := rfl
        have hw'' :
            (piT.map φ.snd).hom.iso.hom.1.left.hom ≫
                (b.iso.inv.hom.iso.hom.1.left.hom ≫
                  (yoneda.map b.fst.obj.of.obj.map ≫
                    yoneda.map (pullback.fst Y.structureMap T.as.unop.hom))) =
              a.iso.inv.hom.iso.hom.1.left.hom ≫
                (yoneda.map curveHom ≫
                  (yoneda.map b.fst.obj.of.obj.map ≫
                    yoneda.map (pullback.fst Y.structureMap T.as.unop.hom))) := by
          rw [← Category.assoc, hw', Category.assoc]
        rw [hsec, hfam, Category.assoc, hw'']⟩⟩
      map_id := by
        intro x
        rfl
      map_comp := by
        intro x y z f g
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The strong transformation `F : U ⟶ h_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism"]
def universalTargetMorphism (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    (tautologicalCurve Y n β).1 ⟶ universalTargetCodomain Y where
  app := universalTargetMorphismApp Y n β
  naturality {T T'} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      let x' := ((tautologicalCurve Y n β).1.map f).toFunctor.obj x
      let a := f.as.unop.left
      change
        yoneda.preimage (x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom) ≫
          x'.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T'.as.unop.hom =
        a ≫ yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.as.unop.hom
      apply yoneda.map_injective
      simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc]
      let ξ := x.fst.obj.of.obj
      let q := degreeForgetfulMorphism Y n β
      let π := Pseudofunctor.StrongTrans.vcomp
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
        (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
      let G := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
      -- The comma isomorphism is transported by the two naturality comparisons.
      have hα : x'.iso.inv =
          (π.naturality f).hom.toNatTrans.app x.snd ≫ (G.map f).toFunctor.map x.iso.inv ≫
            (q.naturality f).inv.toNatTrans.app x.fst := by
        change ((TauCeti.Stack.twoFiberProduct.map q π f.as).obj x).iso.inv = _
        rfl
      have hπ : ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom =
          𝟙 _ := by
        let S := Spec (.of ℂ)
        let C := universalPrestableCurve.{0} n
        let ρ := C.projectionOver S
        let ι := markedCurveStackLiftToFamilies n S
        have hρ : (ρ.naturality f).hom = 𝟙 _ := rfl
        have hLeft : (catULift.{1}.mapComp ((C.over S).map f) (ρ.app T')).inv = 𝟙 _ := rfl
        have hRight : (catULift.{1}.mapComp (ρ.app T)
            (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).map f)).hom =
            𝟙 _ := rfl
        have hLift : ((liftStrongTrans.{1} ρ).naturality f).hom = 𝟙 _ := by
          simp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
            hρ, PrelaxFunctor.map₂_id, hLeft, hRight, Category.id_comp]
          exact Category.id_comp _
        change ((((liftStrongTrans.{1} ρ) ≫ ι).naturality f).hom.toNatTrans.app
          x.snd).hom.iso.hom.1.left.hom = _
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hLift, Cat.Hom₂.id_app,
          (ι.app T').toFunctor.map_id, Category.id_comp]
        rfl
      have hq : ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
          yoneda.map (pullback.fst ξ.curve.toBase a) =
          pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map a) :=
        ((Iso.inv_comp_eq (PreservesPullback.iso yoneda ξ.curve.toBase a)).2
          (PreservesPullback.iso_hom_fst yoneda ξ.curve.toBase a).symm)
      have hmap : x'.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T'.as.unop.hom =
          pullback.fst ξ.curve.toBase a ≫ ξ.map ≫ pullback.fst Y.structureMap T.as.unop.hom := by
        let k := pullback.map (pullback.snd Y.structureMap T.as.unop.hom) a
          Y.structureMap T'.as.unop.hom (pullback.fst Y.structureMap T.as.unop.hom) (𝟙 _) T.as.unop.hom
          (by simp [pullback.condition]) (by simp [a])
        change ((ξ.pullback a).map ≫ k) ≫ pullback.fst _ _ = _
        dsimp only [k, pullback.map]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, PrestableMap.pullback_map_fst,
          Category.assoc]
      let η := MarkedCurveSections.familyOf (n := n) (T := T.as.unop.left) x.snd.obj
      have hsec : x'.snd.val.section_.hom ≫ pullback.fst η.space.hom.hom (yoneda.map a) =
          yoneda.map a ≫ x.snd.val.section_.hom := by
        exact SplitEpi.pullback_section_fst _ _
      have hpull : ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
          pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map a) =
          pullback.fst η.space.hom.hom (yoneda.map a) ≫ x.iso.inv.hom.iso.hom.1.left.hom := by
        exact pullback.lift_fst _ _ _
      have hαUnderlying : x'.iso.inv.hom.iso.hom.1.left.hom =
          ((π.naturality f).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom ≫
            ((G.map f).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
            ((q.naturality f).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
        rw [hα]
        rfl
      -- The transported section lies over the original section on the source curve.
      have hsection : x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map (pullback.fst ξ.curve.toBase a) =
          yoneda.map a ≫ x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom := by
        simp only [hαUnderlying, hπ, Category.id_comp, Category.assoc, hq,
          hpull, reassoc_of% hsec]
      rw [← yoneda.map_comp, hmap]
      simp only [yoneda.map_comp, reassoc_of% hsection]
      rfl))
    (by
      intros
      apply ULift.ext
      exact Discrete.hom_eq))
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply ULift.ext
    exact Discrete.hom_eq
  naturality_id := by
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply ULift.ext
    exact Discrete.hom_eq
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply ULift.ext
    exact Discrete.hom_eq

end HodgeAtoms.Stack
