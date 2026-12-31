module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.point_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_v
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map)

namespace HodgeAtoms.Stack

/-- Mark a section of the restricted diagram on its original scheme
using the projection of the specified native model. -/
theorem chartNativeMarkedRepresentative {Base W : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    {Q : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Q (StackOver.ofSlice F hF hStk).X)
    (w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (cW : W ⟶ Base) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((w.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW)) :
    let H := (StackOver.ofSlice F hF hStk).X
    let X := (F.comp catULift.{1}).comp catObjectULift.{2}
    let j := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}
    let θ := chartPointFunctor F cW yW
    let G := Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
    ∀ e : X.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck,
    let Pic := e.functor.op.toPseudofunctor.comp P
    ∀ (m : Q.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := X) Pic).CoGrothendieck)
      (α : map q ⋙ j ⋙ e.inverse ≅ m.functor ⋙ map (totalStackProj Pic)),
    let a := (m.functor ⋙ totalStackComparison Pic) ⋙ coGrothendieckPrecomp e.functor P
    let u₁ := chartNativeProjectionComparison e P (map q) j m.functor α
    ∃ hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck),
    let z : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
    let d := (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)
    let L := θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp P)
    let Z := (StackInGroupoids.twoFiberProduct q w).toSchPseudofunctor
    ∃ (u₂ : Pseudofunctor.CoGrothendieck.map w ⋙ j ≅ d ⋙ (θ ⋙ G)), ∀
      (x : L.CoGrothendieck), ∃ (r : Q.toSchPseudofunctor.obj ⟨op x.base.left⟩)
      (ξ : (q.app ⟨op x.base.left⟩).toFunctor.obj r ≅
        (w.app ⟨op x.base.left⟩).toFunctor.obj ⟨⟨x.base.hom⟩⟩),
      let y : Z.CoGrothendieck := ⟨x.base.left, ⟨r, ⟨⟨x.base.hom⟩⟩, ξ⟩⟩
      (∀ t : x.base ≅ d.obj ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩, t.hom.left = 𝟙 x.base.left →
        ∃ s : (⟨G.obj (θ.obj x.base), x.fiber⟩ : P.CoGrothendieck) ≅ a.obj ⟨x.base.left, r⟩,
        s.hom.base ≫ u₁.inv.app ⟨x.base.left, r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base.left).map ξ.hom) ≫
          u₂.hom.app ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩ = G.map (θ.map t.hom)) ∧
      ∃ (e : L.CoGrothendieck ≌ Z.CoGrothendieck)
        (v : e.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅
          Pseudofunctor.CoGrothendieck.forget L ⋙ Over.forget W)
        (i : e.functor.obj x ≅ y), i.hom.base = v.hom.app x := by
  intro H X j θ G e Pic m α a u₁
  obtain ⟨hz⟩ := nonempty_isTerminal_schemeStack_id W
  obtain ⟨u₂⟩ := chartFibreProduct_v F hF hStk w cW yW hyW hz
  have hj : j.IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have := totalStackComparison_isEquivalence Pic
  have := coGrothendieckPrecomp_isEquivalence e.functor P
  have ha : a.IsEquivalence := Functor.isEquivalence_trans
    (m.functor ⋙ totalStackComparison Pic) (coGrothendieckPrecomp e.functor P)
  exact ⟨hz, u₂, @chartMarkedPointOverScheme W Q H q w _ _ _ _ θ G P a j ha hj u₁ hz u₂⟩

end HodgeAtoms.Stack
