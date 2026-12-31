module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_comparison
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

/-- At a scheme point the chart comparison on the second leg lies over the identity. -/
theorem chartSchemeLegPoint {W : Scheme.{u}}
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck))
    (x : Over W) :
    let z : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
    let d := (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)
    ∃ t : x ≅ d.obj ⟨x.left, ⟨⟨x.hom⟩⟩⟩, t.hom.left = 𝟙 x.left := by
  intro z d
  let y : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨x.left, ⟨⟨x.hom⟩⟩⟩
  have h : (hz.from y).base ≫ 𝟙 W = x.hom := (hz.from y).fiber.eq.symm
  have ht : 𝟙 x.left ≫ (d.obj y).hom = x.hom := by
    change 𝟙 x.left ≫ (hz.from y).base = x.hom
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans h)
  exact ⟨Over.isoMk (Iso.refl _) ht, rfl⟩

/-- A comparison of the first marked objects with its prescribed projection
gives a marked equivalence over schemes. -/
theorem chartMarkedTotalOnScheme
    {W : Scheme.{0}} {Q H : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Q H) (w : StackInGroupoids.Hom (schemeStack W) H)
    {C B : Type*} [Category* C] [Category* B]
    (θ : Over W ⥤ C) (G : C ⥤ B) (A : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat)
    (a : Q.toSchPseudofunctor.CoGrothendieck ⥤ A.CoGrothendieck)
    (j : H.toSchPseudofunctor.CoGrothendieck ⥤ B)
    [a.IsEquivalence] [j.IsEquivalence]
    (u₁ : Pseudofunctor.CoGrothendieck.map q ⋙ j ≅ a ⋙ Pseudofunctor.CoGrothendieck.forget A)
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck)) :
    let z : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
    let d := (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)
    let L := θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)
    let Z := (StackInGroupoids.twoFiberProduct q w).toSchPseudofunctor
    ∀ (u₂ : Pseudofunctor.CoGrothendieck.map w ⋙ j ≅ d ⋙ (θ ⋙ G))
      (x : L.CoGrothendieck) (r : Q.toSchPseudofunctor.obj ⟨op x.base.left⟩)
      (ξ : (q.app ⟨op x.base.left⟩).toFunctor.obj r ≅
        (w.app ⟨op x.base.left⟩).toFunctor.obj ⟨⟨x.base.hom⟩⟩),
      let y : Z.CoGrothendieck := ⟨x.base.left, ⟨r, ⟨⟨x.base.hom⟩⟩, ξ⟩⟩
      (∀ t : x.base ≅ d.obj ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩, t.hom.left = 𝟙 x.base.left →
        ∃ s : (⟨G.obj (θ.obj x.base), x.fiber⟩ : A.CoGrothendieck) ≅ a.obj ⟨x.base.left, r⟩,
        s.hom.base ≫ u₁.inv.app ⟨x.base.left, r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base.left).map ξ.hom) ≫
          u₂.hom.app ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩ = G.map (θ.map t.hom)) →
      ∃ (e : L.CoGrothendieck ≌ Z.CoGrothendieck)
        (v : e.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅
          Pseudofunctor.CoGrothendieck.forget L ⋙ Over.forget W)
        (i : e.functor.obj x ≅ y), i.hom.base = v.hom.app x := by
  intro z d L Z u₂ x r ξ y h
  have hd : d.IsEquivalence := by
    have : (Over.post (X := z)
        (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)).IsEquivalence :=
      totalCategory_overPost_isEquivalence (schemeStack W) z
    have : (Over.equivalenceOfIsTerminal hz).inverse.IsEquivalence :=
      CategoryTheory.Equivalence.isEquivalence_inverse _
    exact Functor.isEquivalence_trans (Over.equivalenceOfIsTerminal hz).inverse
      (Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor))
  obtain ⟨t, ht⟩ := chartSchemeLegPoint hz x.base
  obtain ⟨s, hs⟩ := h t ht
  obtain ⟨e, v, i, hi⟩ := @chartMarkedTotalComparison _ _ _ q w _ _ _ _ _ _ _ _ θ G A a d j inferInstance hd inferInstance u₁ u₂ (Over.forget W)
    x y s t hs (𝟙 x.base.left) ((Category.comp_id _).trans ht)
  exact ⟨e, v, i, (Category.comp_id _).symm.trans hi⟩

end HodgeAtoms.Stack
