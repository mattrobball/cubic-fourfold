module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests.api
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Two chart tests over a common scheme, open immersions with the same
range on the actual tests, come from isomorphic tests over the chart. -/
theorem markedOpenTestPair {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (D : Over p ⥤ Over q) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := p) (AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget G) ⋙ Over.iteratedSliceForward (AsSmall.down.obj p).base
    ∀ (i : Q ≅ D ⋙ P) (V : Over p) (Y : Over q) (W : U.Opens)
      (o : IsOpenImmersion (P₀.obj Y).hom) (_ : HEq (P₀.obj Y).hom.opensRange W)
      (u : IsOpenImmersion (Q₀.obj V).hom) (_ : HEq (Q₀.obj V).hom.opensRange W),
      Nonempty (D.obj V ≅ Y) ∧ Mono (P.obj Y).hom := by
  intro P Q P₀ Q₀ i V Y W o ho u hu
  have transfer : ∀ {X U' : Scheme.{0}} (h : X = U') {A : Scheme.{0}} (f : A ⟶ X)
      [IsOpenImmersion f] (W' : U'.Opens), HEq f.opensRange W' →
      IsOpenImmersion (f ≫ eqToHom h) ∧ Set.range ⇑(f ≫ eqToHom h) = W'.carrier := by
    intro X U' h A f hf W' hW'
    cases h
    have hWW : f.opensRange = W' := eq_of_heq hW'
    have hc : W'.carrier = Set.range ⇑f := by
      rw [← hWW]
      exact Scheme.Hom.coe_opensRange f
    simp only [eqToHom_refl, Category.comp_id]
    exact ⟨hf, hc.symm⟩
  haveI := o
  obtain ⟨oP₀, hrP₀⟩ := transfer hq (P₀.obj Y).hom W ho
  haveI := u
  obtain ⟨oQ₀, hrQ₀⟩ := transfer hp (Q₀.obj V).hom W hu
  have hPobj : (P.obj Y).hom = (P₀.obj Y).hom ≫ eqToHom hq := rfl
  have hQobj : (Q.obj V).hom = (Q₀.obj V).hom ≫ eqToHom hp := rfl
  have oP : IsOpenImmersion (P.obj Y).hom := by
    rw [hPobj]
    exact oP₀
  have oQ : IsOpenImmersion (Q.obj V).hom := by
    rw [hQobj]
    exact oQ₀
  have hrP : Set.range ⇑(P.obj Y).hom = W.carrier := by
    rw [hPobj]
    exact hrP₀
  have hrQ : Set.range ⇑(Q.obj V).hom = W.carrier := by
    rw [hQobj]
    exact hrQ₀
  haveI := oP
  haveI := oQ
  have hrange : Set.range ⇑(Q.obj V).hom = Set.range ⇑(P.obj Y).hom :=
    hrQ.trans hrP.symm
  let e := IsOpenImmersion.isoOfRangeEq (Q.obj V).hom (P.obj Y).hom hrange
  have fac := IsOpenImmersion.isoOfRangeEq_hom_fac (Q.obj V).hom (P.obj Y).hom hrange
  let j : Q.obj V ≅ P.obj Y := Over.isoMk e fac
  let iso1 : P.obj (D.obj V) ≅ P.obj Y := (i.app V).symm ≪≫ j
  have hPeq : P.IsEquivalence := (normalSheafChartTests_site F site q hq).1
  haveI := hPeq
  refine ⟨⟨P.preimageIso iso1⟩, ?_⟩
  infer_instance

end HodgeAtoms.Stack
