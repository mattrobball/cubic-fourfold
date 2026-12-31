module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u v

/-- Every descent datum of section-extended families has a pushed-forward descent datum
of marked families: forget the section from each object and map each compatibility
morphism by the forgetful transformation. -/
@[blueprint "section_descent_baseOf"]
theorem sectionDescentBase (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    (X : ι → Scheme.{u}) (p : ∀ i, X i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p) :
    ∃ E : (markedCurveStack.{u} n).DescentData p,
      (∀ i, E.obj i = (D.obj i).obj) ∧
      ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
        (f : T ⟶ X i) (g : T ⟶ X j)
        (hf : f ≫ p i = q) (hg : g ≫ p j = q),
        HEq (E.hom q f g hf hg)
          (((markedCurveSectionData.{u} n).projection.app ⟨op T⟩).toFunctor.map
            (D.hom q f g hf hg)) := by
  refine ⟨{ obj := fun i => (D.obj i).obj,
             hom := fun {T} q {i₁ i₂} f₁ f₂ hf₁ hf₂ =>
               ((markedCurveSectionData.{u} n).projection.app ⟨op T⟩).toFunctor.map
                 (D.hom q f₁ f₂ hf₁ hf₂)
             , pullHom_hom := ?_
             , hom_self := ?_
             , hom_comp := ?_ }, fun i => rfl, ?_⟩
  · intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
    subst gf₁
    subst gf₂
    subst q'
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
    have key := congrArg (((markedCurveSectionData.{u} n).projection.app ⟨op Y'⟩).toFunctor.map)
      (D.pullHom_hom g q (g ≫ q) rfl f₁ f₂ hf₁ hf₂ (g ≫ f₁) (g ≫ f₂) rfl rfl)
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at key
    rw [Functor.map_comp, Functor.map_comp] at key
    have hb : ((markedCurveSectionData.{u} n).projection.app ⟨op Y'⟩).toFunctor.map
          (((markedCurveSectionData.{u} n).curve.map g.op.toLoc).toFunctor.map (D.hom q f₁ f₂ hf₁ hf₂))
        = ((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map
            (((markedCurveSectionData.{u} n).projection.app ⟨op Y⟩).toFunctor.map
              (D.hom q f₁ f₂ hf₁ hf₂)) :=
      rfl
    have ha : ((markedCurveSectionData.{u} n).projection.app ⟨op Y'⟩).toFunctor.map
          (((markedCurveSectionData.{u} n).curve.mapComp' f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc
              (by aesop)).hom.toNatTrans.app (D.obj i₁))
        = (Pseudofunctor.mapComp' (markedCurveStack.{u} n) f₁.op.toLoc g.op.toLoc (g ≫ f₁).op.toLoc
            (by aesop)).hom.toNatTrans.app ((D.obj i₁).obj) :=
      rfl
    have hc : ((markedCurveSectionData.{u} n).projection.app ⟨op Y'⟩).toFunctor.map
          (((markedCurveSectionData.{u} n).curve.mapComp' f₂.op.toLoc g.op.toLoc (g ≫ f₂).op.toLoc
              (by aesop)).inv.toNatTrans.app (D.obj i₂))
        = (Pseudofunctor.mapComp' (markedCurveStack.{u} n) f₂.op.toLoc g.op.toLoc (g ≫ f₂).op.toLoc
            (by aesop)).inv.toNatTrans.app ((D.obj i₂).obj) :=
      rfl
    show _ = ((markedCurveSectionData.{u} n).projection.app ⟨op Y'⟩).toFunctor.map
      (D.hom (g ≫ q) (g ≫ f₁) (g ≫ f₂))
    rw [← key]
    simp only [ha, hb, hc]
    rfl
  · intro T q i g hg
    have h := congrArg (((markedCurveSectionData.{u} n).projection.app ⟨op T⟩).toFunctor).map
      (D.hom_self q g hg)
    exact h.trans (((markedCurveSectionData.{u} n).projection.app ⟨op T⟩).toFunctor.map_id _)
  · intro T q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
    have h := congrArg (((markedCurveSectionData.{u} n).projection.app ⟨op T⟩).toFunctor).map
      (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)
    rw [Functor.map_comp] at h
    exact h
  · intro T q i j f g hf hg
    exact HEq.rfl

end HodgeAtoms.Stack
