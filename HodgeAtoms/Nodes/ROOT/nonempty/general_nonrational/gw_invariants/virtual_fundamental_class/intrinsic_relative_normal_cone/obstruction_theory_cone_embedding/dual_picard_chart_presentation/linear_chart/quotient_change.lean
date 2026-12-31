module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.site_mark

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Compare two equivalences over a base at marked objects with a prescribed base arrow. -/
theorem chartMarkedSpan {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (P : A ⥤ D) (Q : B ⥤ D) (R : C ⥤ D) (F : A ≌ C) (G : B ≌ C)
    (u : F.functor ⋙ R ≅ P) (v : G.functor ⋙ R ≅ Q)
    (x : A) (y : B) (i : F.functor.obj x ≅ G.functor.obj y)
    (o : Q.obj y ⟶ P.obj x)
    (hi : R.map i.hom ≫ v.hom.app y ≫ o = u.hom.app x) :
    ∃ (g : A ≌ B) (w : g.functor ⋙ Q ≅ P) (j : g.functor.obj x ≅ y),
      Q.map j.hom ≫ o = w.hom.app x := by
  let g := F.trans G.symm
  let w : g.functor ⋙ Q ≅ P := Functor.isoWhiskerLeft g.functor v.symm ≪≫
    Functor.isoWhiskerLeft F.functor (Functor.isoWhiskerRight G.counitIso R) ≪≫ u
  let k : G.functor.obj (g.functor.obj x) ≅ G.functor.obj y :=
    G.counitIso.app (F.functor.obj x) ≪≫ i
  let j := G.functor.preimageIso k
  have hj : G.functor.map j.hom = k.hom := G.functor.map_preimage k.hom
  refine ⟨g, w, j, ?_⟩
  change Q.map j.hom ≫ o = v.inv.app (g.functor.obj x) ≫
    R.map (G.counitIso.hom.app (F.functor.obj x)) ≫ u.hom.app x
  apply (cancel_epi (v.hom.app (g.functor.obj x))).mp
  rw [← Category.assoc, ← v.hom.naturality j.hom, Functor.comp_map, hj]
  change (R.map (G.counitIso.hom.app (F.functor.obj x) ≫ i.hom) ≫ v.hom.app y) ≫ o = _
  rw [R.map_comp, Category.assoc, Category.assoc, hi,
    ← Category.assoc (v.hom.app (g.functor.obj x)), v.hom_inv_id_app, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Changing universes and then transporting sheaves across the chart preserves
the trivial quotient object above the corresponding section. -/
theorem chartMarkedQuotientChange {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{0} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (Θ : D ⥤ C) [Θ.IsEquivalence]
    (hK : Θ.inducedTopology J = K) {A B : Sheaf J AddCommGrpCat.{1}} (d : A ⟶ B)
    {A' B' : Sheaf K AddCommGrpCat.{0}} (d' : A' ⟶ B') :
    let L := Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} K
    ∀ (a : (L.obj A').obj ≅ Θ.op ⋙ A.obj) (b : (L.obj B').obj ≅ Θ.op ⋙ B.obj),
    (L.map d').hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op d.hom →
    ∀ (t : D) (s : (B'.over t).obj.obj (op (Over.mk (𝟙 t)))),
    let Q := Θ.op.toPseudofunctor.comp (abelianQuotientStack J A B d)
    let Q' := abelianQuotientStack K A' B' d'
    let x : Q.CoGrothendieck :=
      ⟨t, trivialQuotientObject J A B d (Θ.obj t) (b.hom.app (op t) (ULift.up s))⟩
    let y : Q'.CoGrothendieck := ⟨t, trivialQuotientObject K A' B' d' t s⟩
    ∃ (g : Q'.CoGrothendieck ≌ Q.CoGrothendieck)
      (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ Pseudofunctor.CoGrothendieck.forget Q')
      (i : g.functor.obj y ≅ x), i.hom.base = v.hom.app y := by
  intro L a b h t s Q Q' x y
  obtain ⟨F, u, i, hi⟩ := chartULiftMarkedTotal d' t s
  obtain ⟨G, v, j, hj⟩ := chartSiteMarkedTotal Θ hK d (L.map d') a b h t (ULift.up s)
  let R := Pseudofunctor.CoGrothendieck.forget
    (abelianQuotientStack K (L.obj A') (L.obj B') (L.map d'))
  have hbase : R.map (i ≪≫ j.symm).hom ≫ v.hom.app x ≫ 𝟙 t = u.hom.app y := by
    change R.map (i.hom ≫ j.inv) ≫ v.hom.app x ≫ 𝟙 t = _
    erw [R.map_comp, Category.comp_id (v.hom.app x), Category.assoc]
    change R.map j.hom = v.hom.app x at hj
    change R.map i.hom = u.hom.app y at hi
    erw [← hj, ← hi]
    change R.map i.hom ≫ R.map j.inv ≫ R.map j.hom = R.map i.hom
    erw [← R.map_comp, j.inv_hom_id, R.map_id, Category.comp_id]
  obtain ⟨g, w, k, hk⟩ := chartMarkedSpan (Pseudofunctor.CoGrothendieck.forget Q')
    (Pseudofunctor.CoGrothendieck.forget Q) R F G u v y x (i ≪≫ j.symm) (𝟙 t) hbase
  exact ⟨g, w, k, (Category.comp_id _).symm.trans hk⟩
end HodgeAtoms.Stack
