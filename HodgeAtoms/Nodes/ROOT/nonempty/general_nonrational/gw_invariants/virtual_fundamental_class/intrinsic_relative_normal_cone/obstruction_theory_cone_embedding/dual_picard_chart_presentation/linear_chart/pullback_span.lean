module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.quotient_change
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- To compare two marked total categories presented by one categorical
pullback it suffices to identify their explicit triples over the base arrow. -/
theorem chartMarkedPullbackSpan
    {A B C D E T : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* E] [Category* T] {f : C ⥤ E} {g : D ⥤ E}
    (P : A ⥤ D) (Q : B ⥤ D) (U : D ⥤ T)
    (F : A ⥤ CategoricalPullback f g) (G : B ⥤ CategoricalPullback f g)
    [F.IsEquivalence] [G.IsEquivalence]
    (p : F ⋙ CategoricalPullback.π₂ f g ≅ P) (q : G ⋙ CategoricalPullback.π₂ f g ≅ Q)
    (x : A) (y : B) {a b : C} {u : f.obj a ≅ g.obj (P.obj x)}
    {v : f.obj b ≅ g.obj (Q.obj y)}
    (i : F.obj x ≅ ⟨a, P.obj x, u⟩) (j : G.obj y ≅ ⟨b, Q.obj y, v⟩)
    (hi : i.hom.snd = p.hom.app x) (hj : j.hom.snd = q.hom.app y)
    (s : a ≅ b) (t : P.obj x ≅ Q.obj y)
    (h : f.map s.hom ≫ v.hom = u.hom ≫ g.map t.hom)
    (o : U.obj (Q.obj y) ⟶ U.obj (P.obj x)) (ho : U.map t.hom ≫ o = 𝟙 _) :
    ∃ (e : A ≌ B) (w : e.functor ⋙ (Q ⋙ U) ≅ P ⋙ U) (k : e.functor.obj x ≅ y),
      U.map (Q.map k.hom) ≫ o = w.hom.app x := by
  let π := CategoricalPullback.π₂ f g
  let m : F.obj x ≅ G.obj y := i ≪≫ CategoricalPullback.mkIso s t h ≪≫ j.symm
  refine chartMarkedSpan (P ⋙ U) (Q ⋙ U) (π ⋙ U) F.asEquivalence G.asEquivalence
    ((Functor.associator F π U).symm ≪≫ Functor.isoWhiskerRight p U)
    ((Functor.associator G π U).symm ≪≫ Functor.isoWhiskerRight q U)
    x y m o ?_
  change U.map (i.hom.snd ≫ t.hom ≫ j.inv.snd) ≫ (𝟙 _ ≫ U.map (q.hom.app y)) ≫ o =
    𝟙 _ ≫ U.map (p.hom.app x)
  have hj' : j.inv.snd ≫ j.hom.snd = 𝟙 _ :=
    congrArg CategoricalPullback.Hom.snd j.inv_hom_id
  rw [Category.id_comp, Category.id_comp, ← hj, ← hi, U.map_comp, U.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc (U.map j.inv.snd),
    ← U.map_comp, hj', U.map_id, Category.id_comp, ho, Category.comp_id]
  rfl

end HodgeAtoms.Stack
