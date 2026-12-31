module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_transport
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Site transport carries the trivial object at the transported section to the
trivial object at the original section. -/
theorem chartSiteMarkedTrivial {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{0} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (Θ : D ⥤ C) [Θ.IsEquivalence]
    (hK : Θ.inducedTopology J = K) {A B : Sheaf J AddCommGrpCat.{1}} (d : A ⟶ B)
    {A' B' : Sheaf K AddCommGrpCat.{1}} (d' : A' ⟶ B')
    (a : A'.obj ≅ Θ.op ⋙ A.obj) (b : B'.obj ≅ Θ.op ⋙ B.obj)
    (h : d'.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op d.hom)
    (t : D) (s : (B'.over t).obj.obj (op (Over.mk (𝟙 t)))) :
    let x := trivialQuotientObject J A B d (Θ.obj t) (b.hom.app (op t) s)
    let y := trivialQuotientObject K A' B' d' t s
    ∃ η : Θ.op.toPseudofunctor.comp (abelianQuotientStack J A B d) ⟶
        abelianQuotientStack K A' B' d',
      (∀ V : D, (η.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
      Nonempty (y ≅ (η.app ⟨op t⟩).toFunctor.obj x) := by
  intro x y
  obtain ⟨η, he, hp⟩ := csa_siteTransportWithComponent Θ hK d d' a b h
  refine ⟨η, he, ?_⟩
  let W := Over.mk (𝟙 t)
  let V := (Over.post Θ).obj W
  let p := abelianSheafToGrpSheafObjEquiv (A.over (Θ.obj t)) (op V) (Multiplicative.ofAdd 0)
  obtain ⟨q, hq⟩ := hp t x W p
  refine chartTrivialIsoOfSection _ s q (hq.trans ?_)
  have hV : V.hom = 𝟙 (Θ.obj t) := Θ.map_id t
  have hzero : x.toB V p = b.hom.app (op t) s := by
    rw [trivialQuotientObject_toB J A B d (Θ.obj t) _ V 0, map_zero, zero_add]
    change B.obj.map V.hom.op (b.hom.app (op t) s) = _
    rw [hV]
    exact ConcreteCategory.congr_hom (B.obj.map_id (op (Θ.obj t))) (b.hom.app (op t) s)
  rw [hzero]
  exact ConcreteCategory.congr_hom (b.hom_inv_id_app (op t)) s

/-- Total equivalence over the chart site in the direction of restriction of
torsors, with the trivial object marked over the identity. -/
theorem chartSiteMarkedTotal {C : Type 1} [Category.{1} C] {D : Type 1} [Category.{0} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (Θ : D ⥤ C) [Θ.IsEquivalence]
    (hK : Θ.inducedTopology J = K) {A B : Sheaf J AddCommGrpCat.{1}} (d : A ⟶ B)
    {A' B' : Sheaf K AddCommGrpCat.{1}} (d' : A' ⟶ B')
    (a : A'.obj ≅ Θ.op ⋙ A.obj) (b : B'.obj ≅ Θ.op ⋙ B.obj)
    (h : d'.hom ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op d.hom)
    (t : D) (s : (B'.over t).obj.obj (op (Over.mk (𝟙 t)))) :
    let Q := Θ.op.toPseudofunctor.comp (abelianQuotientStack J A B d)
    let Q' := abelianQuotientStack K A' B' d'
    let x : Q.CoGrothendieck := ⟨t, trivialQuotientObject J A B d (Θ.obj t) (b.hom.app (op t) s)⟩
    let y : Q'.CoGrothendieck := ⟨t, trivialQuotientObject K A' B' d' t s⟩
    ∃ (g : Q.CoGrothendieck ≌ Q'.CoGrothendieck)
      (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Q' ≅ Pseudofunctor.CoGrothendieck.forget Q)
      (i : g.functor.obj x ≅ y), i.hom.base = v.hom.app x := by
  intro Q Q' x y
  obtain ⟨η, he, ⟨j⟩⟩ := chartSiteMarkedTrivial Θ hK d d' a b h t s
  have := coGrothendieckMap_isEquivalence η (fun a => he a.as.unop)
  exact ⟨(Pseudofunctor.CoGrothendieck.map η).asEquivalence, Iso.refl _,
    (Pseudofunctor.CoGrothendieck.ι Q' t).mapIso j.symm, rfl⟩
end HodgeAtoms.Stack
