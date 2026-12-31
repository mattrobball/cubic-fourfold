module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.total_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.categorical_pullback_square

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u

/-- Transport a total two-fibre product into a new pullback chart and retain
the image of every point over the specified comparison on the scheme leg. -/
theorem chartMarkedComposite_pullback
    {W : Scheme.{u}} {Q H : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q H) (w : StackInGroupoids.Hom (schemeStack W) H)
    {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (a : Q.toSchPseudofunctor.CoGrothendieck ⥤ A)
    (d : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ D)
    (j : H.toSchPseudofunctor.CoGrothendieck ⥤ B)
    [a.IsEquivalence] [d.IsEquivalence] [j.IsEquivalence]
    (f : A ⥤ B) (g : D ⥤ B)
    (u₁ : Pseudofunctor.CoGrothendieck.map q ⋙ j ≅ a ⋙ f)
    (u₂ : Pseudofunctor.CoGrothendieck.map w ⋙ j ≅ d ⋙ g) :
    ∃ F : (StackInGroupoids.twoFiberProduct q w).toSchPseudofunctor.CoGrothendieck ⥤
        CategoricalPullback f g, F.IsEquivalence ∧
      ∃ p : F ⋙ CategoricalPullback.π₂ f g ≅
        Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q w) ⋙ d,
        ∀ x, ∃ i : F.obj x ≅
          ⟨a.obj ⟨x.base, x.fiber.fst⟩, d.obj ⟨x.base, x.fiber.snd⟩,
            (u₁.app ⟨x.base, x.fiber.fst⟩).symm ≪≫
            j.mapIso ((Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base).mapIso x.fiber.iso) ≪≫
            u₂.app ⟨x.base, x.fiber.snd⟩⟩,
          i.hom.snd = p.hom.app x := by
  obtain ⟨L, hL, p, hp⟩ := exists_isEquivalence_categoricalPullback_twoFiberProduct_marked q w
  obtain ⟨R, hR, t, ht⟩ :=
    exists_equivalence_categoricalPullback_of_equivalences_marked a d j f g u₁ u₂
  let π := CategoricalPullback.π₂ (Pseudofunctor.CoGrothendieck.map q)
    (Pseudofunctor.CoGrothendieck.map w)
  refine ⟨L ⋙ R, inferInstance, Functor.associator L R (CategoricalPullback.π₂ f g) ≪≫
    Functor.isoWhiskerLeft L t ≪≫ (Functor.associator L π d).symm ≪≫
    Functor.isoWhiskerRight p d, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hp x
  obtain ⟨k, hk⟩ := ht ⟨⟨x.base, x.fiber.fst⟩, ⟨x.base, x.fiber.snd⟩,
    (Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base).mapIso x.fiber.iso⟩
  refine ⟨R.mapIso i ≪≫ k, ?_⟩
  change (R.map i.hom).snd ≫ k.hom.snd =
    𝟙 _ ≫ t.hom.app (L.obj x) ≫ 𝟙 _ ≫ d.map (p.hom.app x)
  rw [hk, Category.id_comp, Category.id_comp, ← hi]
  exact t.hom.naturality i.hom

end HodgeAtoms.Stack
