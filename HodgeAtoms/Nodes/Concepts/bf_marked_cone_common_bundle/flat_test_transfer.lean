module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_tests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_test_pair
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_test_transfer.api
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
theorem markedDualPointRestriction {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U) (L : QuasicoherentSheaf U) (W V : Over q) (f : V ⟶ W) :
    let P := normalSheafChartTests F q hq
    let O := site.structureSheafAsSmall.{0,1,1}.over q
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf O) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let M := SheafOfModules.dual.{1} (R := O) (H.obj L)
    ∀ (x : P.obj W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X) (m : M.val.obj (op W)),
      isChartFlatDualPoint F site q hq L W x m →
      isChartFlatDualPoint F site q hq L V (P.map f ≫ x) (M.val.map f.op m) := by
  subst U
  exact markedDualPointRestriction_rfl F site q L W V f

set_option backward.isDefEq.respectTransparency false in
theorem markedFlatTestTransfer {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (E : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) (j : E.obj p ≅ q) (L : QuasicoherentSheaf U) :
    let D := Over.post (X := p) E ⋙ Over.map j.hom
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
      (z : A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X)
      (w : B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y)
      (b : E.op ⋙ X.val.presheaf ⟶ Y.val.presheaf) (i : Q ≅ D ⋙ P),
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X
    (∀ (V : Over p) (x : P.obj (D.obj V) ⟶ C)
        (ξ : A₀.val.obj (op (D.obj V))) (η : B₀.val.obj (op V)),
        isChartFlatDualPoint F site q hq L (D.obj V) x ξ →
        isChartFlatDualPoint G site' p hp L V (i.hom.app V ≫ x) η →
        b.app (op V.left) (z.val.app (op (D.obj V)) ξ) = w.val.app (op V) η) →
    ∀ (V : Over p) (W : Over q) (B : Over U) (r : P.obj W ≅ B) (s : Q.obj V ≅ B)
      (t : B ⟶ C) (m : A₀.val.obj (op W)) (n : B₀.val.obj (op V)),
      isChartFlatDualPoint F site q hq L W (r.hom ≫ t) m →
      isChartFlatDualPoint G site' p hp L V (s.hom ≫ t) n →
      ∃ k : E.obj V.left ≅ W.left,
        b.app (op V.left) (X.val.map k.hom.op (z.val.app (op W) m)) = w.val.app (op V) n := by
  intro D P Q A B S R H I M N A₀ B₀ T T' X Y z w b i C h V W B' r s t m n hm hn
  have hP : P.IsEquivalence := (normalSheafChartTests_site F site q hq).1
  let e := (i.app V).symm ≪≫ s ≪≫ r.symm
  let k : D.obj V ≅ W := P.preimageIso e
  have hk : P.map k.hom = e.hom := by simp [k]
  have hx : i.hom.app V ≫ P.map k.hom ≫ r.hom ≫ t = s.hom ≫ t := by
    rw [hk]
    simp [e]
  have h₁ := markedDualPointRestriction F site q hq L W (D.obj V) k.hom (r.hom ≫ t) m hm
  have h₂ := h V _ _ n h₁ (by rw [hx]; exact hn)
  refine ⟨(Over.forget q).mapIso k, ?_⟩
  exact (congrArg (b.app (op V.left)) (PresheafOfModules.naturality_apply z.val k.hom.op m).symm).trans h₂

end HodgeAtoms.Stack
