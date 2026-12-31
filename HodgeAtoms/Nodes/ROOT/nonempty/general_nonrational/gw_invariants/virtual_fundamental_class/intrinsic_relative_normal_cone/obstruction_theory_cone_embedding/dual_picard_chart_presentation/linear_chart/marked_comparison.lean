module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.pullback_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.marked_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.precomp_twice

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

/-- Compare the native chart total category to a stack pullback by specifying
the two isomorphisms of a single marked triple and their gluing equation. -/
theorem chartMarkedTotalComparison
    {W : Scheme.{u}} {Q H : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q H) (w : StackInGroupoids.Hom (schemeStack W) H)
    {D C B T : Type*} [Category* D] [Category* C] [Category* B] [Category* T]
    (θ : D ⥤ C) (G : C ⥤ B) (A : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat)
    (a : Q.toSchPseudofunctor.CoGrothendieck ⥤ A.CoGrothendieck)
    (d : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ D)
    (j : H.toSchPseudofunctor.CoGrothendieck ⥤ B)
    [a.IsEquivalence] [d.IsEquivalence] [j.IsEquivalence]
    (u₁ : Pseudofunctor.CoGrothendieck.map q ⋙ j ≅ a ⋙ Pseudofunctor.CoGrothendieck.forget A)
    (u₂ : Pseudofunctor.CoGrothendieck.map w ⋙ j ≅ d ⋙ (θ ⋙ G)) (U : D ⥤ T) :
    let L := θ.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp A)
    let Z := (StackInGroupoids.twoFiberProduct q w).toSchPseudofunctor
    let P := Pseudofunctor.CoGrothendieck.forget L
    let R := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q w) ⋙ d
    ∀ (x : L.CoGrothendieck) (y : Z.CoGrothendieck)
      (s : (⟨G.obj (θ.obj x.base), x.fiber⟩ : A.CoGrothendieck) ≅ a.obj ⟨y.base, y.fiber.fst⟩)
      (t : x.base ≅ d.obj ⟨y.base, y.fiber.snd⟩),
      s.hom.base ≫ (u₁.inv.app ⟨y.base, y.fiber.fst⟩ ≫
        j.map ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor y.base).map y.fiber.iso.hom) ≫
          u₂.hom.app ⟨y.base, y.fiber.snd⟩) = G.map (θ.map t.hom) →
      ∀ o : U.obj (R.obj y) ⟶ U.obj (P.obj x), U.map t.hom ≫ o = 𝟙 _ →
      ∃ (e : L.CoGrothendieck ≌ Z.CoGrothendieck) (v : e.functor ⋙ (R ⋙ U) ≅ P ⋙ U)
        (i : e.functor.obj x ≅ y), U.map (R.map i.hom) ≫ o = v.hom.app x := by
  intro L Z P R x y s t h o ho
  obtain ⟨F, hF, p, hp⟩ := exists_equivalence_categoricalPullback_precomp_twice_marked θ G A
  obtain ⟨F', hF', p', hp'⟩ := chartMarkedComposite_pullback q w a d j
    (Pseudofunctor.CoGrothendieck.forget A) (θ ⋙ G) u₁ u₂
  obtain ⟨i, hi⟩ := hp x
  obtain ⟨k, hk⟩ := hp' y
  refine @chartMarkedPullbackSpan _ _ _ _ _ _ _ _ _ _ _ _ _ _ P R U F F' hF hF'
    p p' x y _ _ _ _ i k hi hk s t ?_ o ho
  exact h.trans (Category.id_comp _).symm

end HodgeAtoms.Stack
