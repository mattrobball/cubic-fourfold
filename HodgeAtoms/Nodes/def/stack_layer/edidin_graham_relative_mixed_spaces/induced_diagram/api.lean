module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Limits Bicategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback

universe u

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Transposing a square preserves equivalence of its comparison functor. -/
theorem mixedComparisonTranspose
    {W X Y Z : Type (u+1)}
    [Category.{u} W] [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    (f : W ⥤ X) (g : W ⥤ Y) (p : X ⥤ Z) (r : Y ⥤ Z)
    (e : f ⋙ p ≅ g ⋙ r) (h : (squareComparison f g p r e).IsEquivalence) :
    (squareComparison g f r p e.symm).IsEquivalence := by
  let F := squareComparison f g p r e
  have he : F ⋙ CategoricalPullback.swap p r = squareComparison g f r p e.symm :=
    CategoryTheory.Functor.hext (fun x => CategoricalPullback.swap_obj p r (F.obj x))
      (fun _ _ k => CategoricalPullback.swap_map_heq p r (F.map k))
  rw [← he]
  infer_instance

/-- In a commuting cube with pullbacks on the top and bottom, a cartesian
back face gives a cartesian front face by pasting and cancellation. -/
theorem mixedComparisonFace
    {W X Y Z W' X' Y' Z' : Type (u+1)}
    [Category.{u} W] [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    [Category.{u} W'] [Category.{u} X'] [Category.{u} Y'] [Category.{u} Z']
    (f : W ⥤ X) (g : W ⥤ Y) (p : X ⥤ Z) (r : Y ⥤ Z)
    (f' : W' ⥤ X') (g' : W' ⥤ Y') (p' : X' ⥤ Z') (r' : Y' ⥤ Z')
    (L : W ⥤ W') (A : X ⥤ X') (C : Y ⥤ Y') (m : Z ⥤ Z')
    (α : g ⋙ r ≅ f ⋙ p) (β : g' ⋙ r' ≅ f' ⋙ p')
    (e : p ⋙ m ≅ A ⋙ p') (d : r ⋙ m ≅ C ⋙ r')
    (i : f ⋙ A ≅ L ⋙ f') (j : g ⋙ C ≅ L ⋙ g')
    (h : ∀ x, r'.map (j.inv.app x) ≫ d.inv.app (g.obj x) ≫
        m.map (α.hom.app x) ≫ e.hom.app (f.obj x) =
        β.hom.app (L.obj x) ≫ p'.map (i.inv.app x))
    (hα : (squareComparison g f r p α).IsEquivalence)
    (hβ : (squareComparison g' f' r' p' β).IsEquivalence)
    (hd : (squareComparison r C m r' d).IsEquivalence) :
    (squareComparison f L A f' i).IsEquivalence := by
  have hC : (squareComparison C r r' m d.symm).IsEquivalence :=
    mixedComparisonTranspose r C m r' d hd
  let outer := pasteFiller g f r p α C r' m d.symm
  have h₁ : (squareComparison (g ⋙ C) f r' (p ⋙ m) outer).IsEquivalence :=
    (isEquivalence_squareComparison_paste_iff g f r p α C r' m d.symm).mpr hα
  let moved := topIsoFiller (g ⋙ C) f r' (p ⋙ m) outer (L ⋙ g') j
  have h₂ : (squareComparison (L ⋙ g') f r' (p ⋙ m) moved).IsEquivalence :=
    (isEquivalence_squareComparison_congr_top _ _ _ _ outer _ j).mp h₁
  let target := pasteFiller L f f' A i.symm g' r' p' β
  have h₃ : (squareComparison (L ⋙ g') f r' (A ⋙ p') target).IsEquivalence := by
    refine (isEquivalence_squareComparison_iff_of_transfer (L ⋙ g') f r' (p ⋙ m) moved
      f r' (A ⋙ p') target (𝟭 X) (𝟭 Z') (Iso.refl f) (Iso.refl r') e.symm ?_).mp h₂
    intro x
    change β.hom.app (L.obj x) ≫ p'.map (i.inv.app x) =
      𝟙 _ ≫ (r'.map (j.inv.app x) ≫ d.inv.app (g.obj x) ≫ m.map (α.hom.app x)) ≫
        e.hom.app (f.obj x) ≫ (A ⋙ p').map (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc, Category.assoc]
    exact (h x).symm
  have h₄ := (isEquivalence_squareComparison_paste_iff L f f' A i.symm g' r' p' β).mp h₃
  exact mixedComparisonTranspose L f f' A i.symm h₄

open CategoricalPullback

/-- A compatible lift between two pullbacks of cospans whose leg squares
are cartesian is cartesian over either projection. -/
theorem mixedComparisonFaces
    {X Y Z X' Y' Z' : Type (u+1)}
    [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    [Category.{u} X'] [Category.{u} Y'] [Category.{u} Z']
    (p : X ⥤ Z) (r : Y ⥤ Z) (p' : X' ⥤ Z') (r' : Y' ⥤ Z')
    (L : CategoricalPullback p r ⥤ CategoricalPullback p' r')
    (A : X ⥤ X') (C : Y ⥤ Y') (m : Z ⥤ Z')
    (e : p ⋙ m ≅ A ⋙ p') (d : r ⋙ m ≅ C ⋙ r')
    (i : π₁ p r ⋙ A ≅ L ⋙ π₁ p' r') (j : π₂ p r ⋙ C ≅ L ⋙ π₂ p' r')
    (h : ∀ x, p'.map (i.inv.app x) ≫ e.inv.app x.fst ≫
        m.map x.iso.hom ≫ d.hom.app x.snd =
        (L.obj x).iso.hom ≫ r'.map (j.inv.app x))
    (he : (squareComparison p A m p' e).IsEquivalence)
    (hd : (squareComparison r C m r' d).IsEquivalence) :
    (squareComparison (π₁ p r) L A (π₁ p' r') i).IsEquivalence ∧
    (squareComparison (π₂ p r) L C (π₂ p' r') j).IsEquivalence := by
  let α := CatCommSq.iso (π₁ p r) (π₂ p r) p r
  let β := CatCommSq.iso (π₁ p' r') (π₂ p' r') p' r'
  constructor
  · refine mixedComparisonFace _ _ _ _ _ _ _ _ L A C m α.symm β.symm e d i j ?_
      (mixedComparisonTranspose _ _ _ _ α (show (𝟭 (CategoricalPullback p r)).IsEquivalence from inferInstance))
      (mixedComparisonTranspose _ _ _ _ β (show (𝟭 (CategoricalPullback p' r')).IsEquivalence from inferInstance)) hd
    intro x
    let a := p'.mapIso (i.app x).symm
    let b := r'.mapIso (j.app x).symm
    let t := (e.app x.fst).symm ≪≫ m.mapIso x.iso ≪≫ d.app x.snd
    let s := (L.obj x).iso
    have w : a.hom ≫ t.hom = s.hom ≫ b.hom := h x
    change b.hom ≫ (d.app x.snd).inv ≫ (m.mapIso x.iso).inv ≫ (e.app x.fst).hom =
      s.inv ≫ a.hom
    have w' : b.hom ≫ t.inv = s.inv ≫ a.hom := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    simpa only [t, Iso.trans_inv, Iso.symm_inv, Category.assoc] using w'
  · exact mixedComparisonFace _ _ _ _ _ _ _ _ L C A m α β d e j i h
      (show (𝟭 (CategoricalPullback p r)).IsEquivalence from inferInstance)
      (show (𝟭 (CategoricalPullback p' r')).IsEquivalence from inferInstance) he

set_option backward.isDefEq.respectTransparency true

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))

/-- The specified quotient cell at each induced stage exhibits base change. -/
theorem inducedDiagram_stageComparison {t : ℕ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces (Z := BT t) (Q := Q) q) {v d : ℤ}
    (a : EdidinGrahamStablePair (K := K) t v d)
    (b : Scheme.{u}ᵒᵖ) :
    (squareComparison ((a.toQuotient q).left.app ⟨b⟩).toFunctor
      (((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).stage a).left.app ⟨b⟩).toFunctor
      (D.map.left.app ⟨b⟩).toFunctor ((a.toQuotient (Q := D.base) D.baseAction).left.app ⟨b⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).stageQuotient a) ⟨b⟩))).IsEquivalence := by
  have cmp := twoFibreProductLift_app_eq_squareComparison
    ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).stageQuotient a) ⟨b⟩
  refine Eq.mp (congrArg (fun G => G.IsEquivalence) cmp) ?_
  let qX := q
  let qY := D.baseAction
  let c := a.classifying
  let u := D.map
  let θf := D.overBT
  let π₁X : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left c.left
  let uL : Q.X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor := u.left
  exact twoFibreProduct_changeOfFirstFactor_lift_isEquivalence qX.left qY.left c.left u.left θf
    (StackOver.twoFibreProductBaseChange qX qY c u θf).left
    (StackOver.twoFibreProductBaseChangeCells qX qY c u θf).1.symm
    (StackOver.twoFibreProductBaseChangeCells qX qY c u θf).2.symm
    (StackOver.twoFibreProductLiftWithCells_comm qY c
      (StackOver.Hom.mk' (π₁X ≫ uL)
        (fun U x => u.str_app U ((π₁X.app ⟨Opposite.op U⟩).toFunctor.obj x)))
      (StackOver.twoFibreProductSnd qX c)
      ((α_ π₁X uL qY.left) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
        twoFibreProductComm.{u, u + 1} qX.left c.left)) b


/-- Both common-space projections in the induced mixed diagram give
2-cartesian squares with their designated cells. -/
theorem inducedDiagram_cartesian {t : ℕ} {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (D : EdidinGrahamRelativeMixedSpaces (Z := BT t) (Q := Q) q) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d) :
    IsObstructionBaseChangeSquare ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).stage a)
      ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).common a c) (a.commonFst c q)
      (a.commonFst (Q := D.base) c D.baseAction) ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).fstCell a c) ∧
    IsObstructionBaseChangeSquare ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).stage c)
      ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).common a c) (a.commonSnd c q)
      (a.commonSnd (Q := D.base) c D.baseAction) ((D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d).sndCell a c) := by
  let diag := D.inducedDiagram (K := K) (t := t) (Q := Q) (q := q) v d
  let stage := diag.stage
  let f : (a.common c q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
    (a.commonFst c q).left
  let g : (a.common c q).X.toSchPseudofunctor ⟶ (c.mixed q).X.toSchPseudofunctor :=
    (a.commonSnd c q).left
  let p : (a.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
    (a.toQuotient q).left
  let r : (c.mixed q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
    (c.toQuotient q).left
  let p' : (a.mixed (Q := D.base) D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
    (a.toQuotient (Q := D.base) D.baseAction).left
  let r' : (c.mixed (Q := D.base) D.baseAction).X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor :=
    (c.toQuotient (Q := D.base) D.baseAction).left
  let m : Q.X.toSchPseudofunctor ⟶ D.base.X.toSchPseudofunctor := D.map.left
  let A : (a.mixed q).X.toSchPseudofunctor ⟶ (a.mixed (Q := D.base) D.baseAction).X.toSchPseudofunctor :=
    (stage a).left
  let C : (c.mixed q).X.toSchPseudofunctor ⟶ (c.mixed (Q := D.base) D.baseAction).X.toSchPseudofunctor :=
    (stage c).left
  let e₁ : p ≫ m ≅ A ≫ p' := diag.stageQuotient a
  let e₂ : r ≫ m ≅ C ≫ r' := diag.stageQuotient c
  let comm : f ≫ p ≅ g ≫ r := twoFibreProductComm.{u, u + 1} p r
  let θ : (f ≫ A) ≫ p' ≅ (g ≫ C) ≫ r' :=
    (α_ f A p') ≪≫ whiskerLeftIso f e₁.symm ≪≫ (α_ f p m).symm ≪≫
      whiskerRightIso comm m ≪≫ (α_ g r m) ≪≫ whiskerLeftIso g e₂ ≪≫ (α_ g C r').symm
  let firstLeg : StackOver.Hom (a.common c q) (a.mixed (Q := D.base) D.baseAction) :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.common c q).toOver (a.mixed q).toOver (a.mixed (Q := D.base) D.baseAction).toOver
      (a.commonFst c q) (stage a)
  let secondLeg : StackOver.Hom (a.common c q) (c.mixed (Q := D.base) D.baseAction) :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.common c q).toOver (c.mixed q).toOver (c.mixed (Q := D.base) D.baseAction).toOver
      (a.commonSnd c q) (stage c)
  let L : (a.common c q).X.toSchPseudofunctor ⟶
      (a.common (Q := D.base) c D.baseAction).X.toSchPseudofunctor := (diag.common a c).left
  have hc := StackOver.twoFibreProductLiftWithCells_comm (a.toQuotient (Q := D.base) D.baseAction)
    (c.toQuotient (Q := D.base) D.baseAction) firstLeg secondLeg θ
  let both := fun (b : Scheme.{u}ᵒᵖ) =>
    let z := LocallyDiscrete.mk b
    let i := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (diag.fstCell a c) z)
    let j := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (diag.sndCell a c) z)
    let E := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ z)
    let F := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ z)
    let P := (p'.app z).toFunctor
    let R := (r'.app z).toFunctor
    let M := (m.app z).toFunctor
    let H : CategoricalPullback (p.app z).toFunctor (r.app z).toFunctor ⥤
        CategoricalPullback P R := (L.app z).toFunctor
    let hw (x : CategoricalPullback (p.app z).toFunctor (r.app z).toFunctor) :
        P.map (i.inv.app x) ≫ E.inv.app x.fst ≫ M.map x.iso.hom ≫ F.hom.app x.snd =
          (H.obj x).iso.hom ≫ R.map (j.inv.app x) := by
      have w : P.map (i.inv.app x) ≫ 𝟙 _ ≫ E.inv.app x.fst ≫ 𝟙 _ ≫
          M.map x.iso.hom ≫ 𝟙 _ ≫ F.hom.app x.snd ≫ 𝟙 _ =
          𝟙 _ ≫ (H.obj x).iso.hom ≫ 𝟙 _ ≫ R.map (j.inv.app x) :=
        by
          simp only [i, j, E, F, Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_inv, Pseudofunctor.StrongTrans.isoApp_hom]
          exact congrArg (fun n => (n.as.app z).toNatTrans.app x) hc
      simp only [Category.id_comp] at w
      exact (congrArg (fun k => P.map (i.inv.app x) ≫ E.inv.app x.fst ≫
        M.map x.iso.hom ≫ k) (Category.comp_id (F.hom.app x.snd))).symm.trans w
    mixedComparisonFaces (p.app z).toFunctor (r.app z).toFunctor P R H
      (A.app z).toFunctor (C.app z).toFunctor M E F i j hw
      (inducedDiagram_stageComparison D a b) (inducedDiagram_stageComparison D c b)
  constructor
  · exact ⟨⟨(a.mixed q).X.isGroupoid, (a.mixed (Q := D.base) D.baseAction).X.isGroupoid,
      (a.common (Q := D.base) c D.baseAction).X.isGroupoid, (a.common c q).X.toSchPseudofunctor,
      f, L, diag.fstCell a c, fun b => (both b).1⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  · exact ⟨⟨(c.mixed q).X.isGroupoid, (c.mixed (Q := D.base) D.baseAction).X.isGroupoid,
      (a.common (Q := D.base) c D.baseAction).X.isGroupoid, (a.common c q).X.toSchPseudofunctor,
      g, L, diag.sndCell a c, fun b => (both b).2⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
