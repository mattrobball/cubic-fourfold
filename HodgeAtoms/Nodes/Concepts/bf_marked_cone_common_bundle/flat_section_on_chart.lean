module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_tests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_test_transfer
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
def MarkedFlatArrowsAgree {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (E : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) (L : QuasicoherentSheaf U) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let A := flatSlice_vectorModuleRealization F site q
    let B := flatSlice_vectorModuleRealization G site' p
    let S := site.structureSheafAsSmall.{0,1,1}.over q
    let R := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let A₀ := SheafOfModules.dual.{1} (R := S) M
    let B₀ := SheafOfModules.dual.{1} (R := R) N
    let T := site.structureSheafAsSmall.{0,1,1}
    let T' := site'.structureSheafAsSmall.{0,1,1}
    ∀ (X : SheafOfModules.{1} (ringCatSheaf T)) (Y : SheafOfModules.{1} (ringCatSheaf T'))
      (b : E.op ⋙ X.val.presheaf ⟶ Y.val.presheaf)
      (H₁ : (A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X) → Prop)
      (H₂ : (B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y) → Prop) , Prop := by
  intro P Q A B S R H I M N A₀ B₀ T T' X Y b H₁ H₂
  exact (
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X
    (∀ (z : A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X)
       (w : B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y),
      H₁ z → H₂ w → ∃ j : E.obj p ≅ q,
      let D := Over.post (X := p) E ⋙ Over.map j.hom
      ∃ i : Q ≅ D ⋙ P,
      ∀ (V : Over p) (x : P.obj (D.obj V) ⟶ C)
        (ξ : A₀.val.obj (op (D.obj V))) (η : B₀.val.obj (op V)),
        isChartFlatDualPoint F site q hq L (D.obj V) x ξ →
        isChartFlatDualPoint G site' p hp L V (i.hom.app V ≫ x) η →
        b.app (op V.left) (z.val.app (op (D.obj V)) ξ) = w.val.app (op V) η))

set_option backward.isDefEq.respectTransparency false in
theorem markedFlatSectionOnChart {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (E : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) (L : QuasicoherentSheaf U) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let A := flatSlice_vectorModuleRealization F site q
    let B := flatSlice_vectorModuleRealization G site' p
    let S := site.structureSheafAsSmall.{0,1,1}.over q
    let R := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let A₀ := SheafOfModules.dual.{1} (R := S) M
    let B₀ := SheafOfModules.dual.{1} (R := R) N
    let T := site.structureSheafAsSmall.{0,1,1}
    let T' := site'.structureSheafAsSmall.{0,1,1}
    ∀ (X : SheafOfModules.{1} (ringCatSheaf T)) (Y : SheafOfModules.{1} (ringCatSheaf T'))
      (b : E.op ⋙ X.val.presheaf ⟶ Y.val.presheaf)
      (H₁ : (A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X) → Prop)
      (H₂ : (B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y) → Prop),
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X
    MarkedFlatArrowsAgree F G site site' q p hq hp E L X Y b H₁ H₂ →
    ∀ (T₀ : Over U) (t : T₀ ⟶ C)
      (x : Σ V, X.val.obj (op V)) (y : Σ V, Y.val.obj (op V)),
    (∃ (z : A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X)
        (W : Over q) (r : P.obj W ≅ T₀) (m : A₀.val.obj (op W)),
      H₁ z ∧ isChartFlatDualPoint F site q hq L W (r.hom ≫ t) m ∧
        x = ⟨W.left, z.val.app (op W) m⟩) →
    (∃ (w : B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y)
        (V : Over p) (s : Q.obj V ≅ T₀) (n : B₀.val.obj (op V)),
      H₂ w ∧ isChartFlatDualPoint G site' p hp L V (s.hom ≫ t) n ∧
        y = ⟨V.left, w.val.app (op V) n⟩) →
    ∃ k : E.obj y.1 ≅ x.1, b.app (op y.1) (X.val.map k.hom.op x.2) = y.2 := by
  intro P Q A B S R H I M N A₀ B₀ T T' X Y b H₁ H₂ C ha T₀ t x y hx hy
  obtain ⟨z,W,r,m,hz,hm,rfl⟩ := hx
  obtain ⟨w,V,s,n,hw,hn,rfl⟩ := hy
  unfold MarkedFlatArrowsAgree at ha
  obtain ⟨j,i,hi⟩ := ha z w hz hw
  exact markedFlatTestTransfer F G site site' q p hq hp E j L X Y z w b i hi V W T₀ r s t m n hm hn

end HodgeAtoms.Stack
