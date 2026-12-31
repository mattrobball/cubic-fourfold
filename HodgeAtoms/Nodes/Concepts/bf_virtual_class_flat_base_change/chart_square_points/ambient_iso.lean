module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option backward.isDefEq.respectTransparency false in
/-- The ambient comparison supplies the second component of a lift with prescribed first component. -/
theorem exists_chartPair_iso (e : g ≫ p ≅ p' ≫ i)
    (W : RelativeConeEmbeddingChart p)
    {P₁ D : Scheme.{0}} (r : P₁ ⟶ W.P) (uP : D ⟶ P₁) (uU : D ⟶ W.U)
    (hpb : IsPullback uP uU r W.i)
    (aP : (schemeStack P₁).toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} W.toTarget i)
    (ef : aP ≫ twoFiberProduct.fst.{1, 0} W.toTarget i ≅ HodgeAtoms.schemeStackMap r) :
    let U : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor := HodgeAtoms.schemeStackMap uU
    let R : (schemeStack P₁).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap r
    let I : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor := HodgeAtoms.schemeStackMap W.i
    let P : (schemeStack D).toSchPseudofunctor ⟶ (schemeStack P₁).toSchPseudofunctor := HodgeAtoms.schemeStackMap uP
    let s : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
    let t : (schemeStack W.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W.toTarget
    let t₁ : (schemeStack P₁).toSchPseudofunctor ⟶ S'.toSchPseudofunctor := aP ≫ twoFiberProduct.snd.{1, 0} t i
    let O : I ≫ t ≅ s ≫ p :=
      Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) t ≪≫ W.overTarget
    let C₂ : t₁ ≫ i ≅ R ≫ t :=
      (chartSquareIso t i aP).symm ≪≫ Bicategory.whiskerRightIso ef t
    let H : P ≫ R ≅ U ≫ I :=
      eqToIso (schemeStackMap_comp_eq uP r).symm ≪≫
        eqToIso (congrArg HodgeAtoms.schemeStackMap hpb.w) ≪≫
        eqToIso (schemeStackMap_comp_eq uU W.i)
    let ψ : (U ≫ s) ≫ p ≅ (P ≫ t₁) ≫ i :=
      α_ U s p ≪≫ Bicategory.whiskerLeftIso U O.symm ≪≫ (α_ U I t).symm ≪≫
        Bicategory.whiskerRightIso H.symm t ≪≫ α_ P R t ≪≫ Bicategory.whiskerLeftIso P C₂.symm ≪≫
        (α_ P t₁ i).symm
    let L := twoFiberProduct.lift.{1, 0} p i g p' e
    let A := twoFiberProduct.lift.{1, 0} p i (U ≫ s) (P ≫ t₁) ψ
    let F := twoFiberProduct.fst.{1, 0} g s
    let G := twoFiberProduct.snd.{1, 0} g s
    let E := twoFiberProduct.iso.{1, 0} g s
    let δ : (G ≫ I) ≫ t ≅ (F ≫ p') ≫ i :=
      α_ G I t ≪≫ Bicategory.whiskerLeftIso G O ≪≫ (α_ G s p).symm ≪≫
        Bicategory.whiskerRightIso E.symm p ≪≫ α_ F g p ≪≫ Bicategory.whiskerLeftIso F e ≪≫ (α_ F p' i).symm
    let M := twoFiberProduct.lift.{1, 0} t i (G ≫ I) (F ≫ p') δ
    ∀ (T : Scheme.{0}) (z : (twoFiberProduct.{1, 0} g s).obj ⟨op T⟩)
      (w : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩),
      z.snd = (U.app ⟨op T⟩).toFunctor.obj w →
      ((M.app ⟨op T⟩).toFunctor.obj z ≅
        (aP.app ⟨op T⟩).toFunctor.obj ((P.app ⟨op T⟩).toFunctor.obj w)) →
      ∃ y : (twoFiberProduct.{1, 0} L A).obj ⟨op T⟩,
        (⟨y.fst, (U.app ⟨op T⟩).toFunctor.obj y.snd,
          ((twoFiberProduct.fst.{1, 0} p i).app ⟨op T⟩).toFunctor.mapIso y.iso⟩ :
            (twoFiberProduct.{1, 0} g s).obj ⟨op T⟩) = z := by
  intro U R I P s t t₁ O C₂ H ψ L A F G E δ M
  intro T z w hz
  obtain ⟨x, k, η⟩ := z
  change k = _ at hz
  subst k
  intro b
  let d := (P.app ⟨op T⟩).toFunctor.obj w
  let o := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp O ⟨op T⟩)).app
    ((U.app ⟨op T⟩).toFunctor.obj w)
  let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp H ⟨op T⟩)).app w
  let f := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ef ⟨op T⟩)).app d
  let a := (aP.app ⟨op T⟩).toFunctor.obj d
  let B := ((twoFiberProduct.snd.{1, 0} t i).app ⟨op T⟩).toFunctor.mapIso b
  let l := (L.app ⟨op T⟩).toFunctor.obj x
  let m := (A.app ⟨op T⟩).toFunctor.obj w
  have hb : b.hom.fst = j.inv ≫ f.inv := by
    have sub : ∀ (x y : (schemeStack W.P).toSchPseudofunctor.obj ⟨op T⟩),
        Subsingleton (x ⟶ y) := fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
    exact (sub _ _).elim _ _
  have hw : (t.app ⟨op T⟩).toFunctor.map b.hom.fst ≫ a.iso.hom =
      (o.hom ≫ (p.app ⟨op T⟩).toFunctor.map η.inv ≫ l.iso.hom) ≫
        (i.app ⟨op T⟩).toFunctor.map B.hom := by
    refine b.hom.w.trans ?_
    simp only [o, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change (𝟙 _ ≫ (O.hom.as.app ⟨op T⟩).toNatTrans.app ((U.app ⟨op T⟩).toFunctor.obj w) ≫ 𝟙 _ ≫ (p.app ⟨op T⟩).toFunctor.map η.inv ≫
      𝟙 _ ≫ l.iso.hom ≫ 𝟙 _) ≫ (i.app ⟨op T⟩).toFunctor.map B.hom = _
    simp only [Category.id_comp, Category.comp_id]
  have hm : m.iso.hom = o.inv ≫ (t.app ⟨op T⟩).toFunctor.map j.inv ≫
      (t.app ⟨op T⟩).toFunctor.map f.inv ≫ a.iso.hom := by
    simp only [o, j, f, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    change 𝟙 _ ≫ (O.inv.as.app ⟨op T⟩).toNatTrans.app ((U.app ⟨op T⟩).toFunctor.obj w) ≫ 𝟙 _ ≫
      (t.app ⟨op T⟩).toFunctor.map ((H.inv.as.app ⟨op T⟩).toNatTrans.app w) ≫ 𝟙 _ ≫
      ((t.app ⟨op T⟩).toFunctor.map ((ef.inv.as.app ⟨op T⟩).toNatTrans.app d) ≫
        ((chartSquareIso t i aP).hom.as.app ⟨op T⟩).toNatTrans.app d) ≫ 𝟙 _ = _
    rw [chartSquareIso_hom_app]
    simp only [Category.id_comp, Category.comp_id, a]
  have h : (p.app ⟨op T⟩).toFunctor.map η.hom ≫ m.iso.hom =
      l.iso.hom ≫ (i.app ⟨op T⟩).toFunctor.map B.hom := by
    rw [hm, ← Functor.map_comp_assoc, ← hb, hw]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ⟨⟨x, w, CategoricalPullback.mkIso (x := l) (y := m) η B h⟩, rfl⟩

end HodgeAtoms.Stack

