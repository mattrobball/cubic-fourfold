module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.scheme_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.point_over

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

/-- Each marked chart object has a representative over its given scheme
with the prescribed projection and a comparison over the identity. -/
theorem chartMarkedPointOverScheme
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
      (x : L.CoGrothendieck), ∃ (r : Q.toSchPseudofunctor.obj ⟨op x.base.left⟩)
      (ξ : (q.app ⟨op x.base.left⟩).toFunctor.obj r ≅
        (w.app ⟨op x.base.left⟩).toFunctor.obj ⟨⟨x.base.hom⟩⟩),
      let y : Z.CoGrothendieck := ⟨x.base.left, ⟨r, ⟨⟨x.base.hom⟩⟩, ξ⟩⟩
      (∀ t : x.base ≅ d.obj ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩, t.hom.left = 𝟙 x.base.left →
        ∃ s : (⟨G.obj (θ.obj x.base), x.fiber⟩ : A.CoGrothendieck) ≅ a.obj ⟨x.base.left, r⟩,
        s.hom.base ≫ u₁.inv.app ⟨x.base.left, r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base.left).map ξ.hom) ≫
          u₂.hom.app ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩ = G.map (θ.map t.hom)) ∧
      ∃ (e : L.CoGrothendieck ≌ Z.CoGrothendieck)
        (v : e.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅
          Pseudofunctor.CoGrothendieck.forget L ⋙ Over.forget W)
        (i : e.functor.obj x ≅ y), i.hom.base = v.hom.app x := by
  intro z d L Z u₂ x
  obtain ⟨t, ht⟩ := chartSchemeLegPoint hz x.base
  let y : (schemeStack W).toSchPseudofunctor.CoGrothendieck :=
    ⟨x.base.left, ⟨⟨x.base.hom⟩⟩⟩
  let X : A.CoGrothendieck := ⟨G.obj (θ.obj x.base), x.fiber⟩
  let e := G.mapIso (θ.mapIso t) ≪≫ (u₂.app y).symm
  have := H.isGroupoid
  obtain ⟨r, s, ξ, h⟩ := chartLiftOverPoint
    (Q := Q.toSchPseudofunctor) (H := H.toSchPseudofunctor) q a
    (Pseudofunctor.CoGrothendieck.forget A) j u₁ X x.base.left
    ((w.app ⟨op x.base.left⟩).toFunctor.obj y.fiber) e
  refine ⟨r, ξ, ?_⟩
  suffices hmark : ∀ t' : x.base ≅ d.obj y, t'.hom.left = 𝟙 x.base.left →
      ∃ s' : X ≅ a.obj ⟨x.base.left, r⟩,
        s'.hom.base ≫ u₁.inv.app ⟨x.base.left, r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base.left).map ξ.hom) ≫
          u₂.hom.app y = G.map (θ.map t'.hom) by
    exact ⟨hmark, chartMarkedTotalOnScheme q w θ G A a j u₁ hz u₂ x r ξ hmark⟩
  · intro t' ht'
    have heq : t' = t := Iso.ext (Over.OverMorphism.ext (ht'.trans ht.symm))
    subst t'
    refine ⟨s, ?_⟩
    have h' := congrArg (· ≫ u₂.hom.app y) h
    change (_ ≫ _ ≫ _) ≫ _ = (G.map (θ.map t.hom) ≫ u₂.inv.app y) ≫ u₂.hom.app y at h'
    simp only [Category.assoc, Iso.inv_hom_id_app] at h'
    have hh := h'.trans (Category.comp_id _)
    erw [Category.assoc, Category.assoc] at hh
    exact hh

end HodgeAtoms.Stack
