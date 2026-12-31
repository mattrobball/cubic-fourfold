module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w w'

namespace HodgeAtoms.Stack

private lemma compCoherencePaste {D Gcat : Type*} [Category D] [Category Gcat]
    (Fb : Gcat ⥤ D)
    {X0 X1 X2 X3 X4 X5 : Gcat} {Y0 Y1 Y2 Y3 Y4 Y7 : D}
    {g1 : X0 ⟶ X1} {g2 : X1 ⟶ X2} {g3 : X2 ⟶ X3}
    {g4 : X0 ⟶ X4} {g5 : X4 ⟶ X5} {g6 : X5 ⟶ X3}
    {d1 : Y1 ⟶ Y2} {d2 : Y2 ⟶ Y3} {d3 : Y3 ⟶ Y4} {d4 : Y1 ⟶ Fb.obj X1}
    {d6 : Fb.obj X2 ⟶ Y4} {d7 : Y0 ⟶ Y1} {d8 : Y0 ⟶ Fb.obj X0}
    {d9 : Fb.obj X3 ⟶ Y7} {d10 : Y4 ⟶ Y7}
    (E1 : g1 ≫ g2 ≫ g3 = g4 ≫ g5 ≫ g6)
    (E2 : d1 ≫ d2 ≫ d3 = d4 ≫ Fb.map g2 ≫ d6)
    (E3 : d7 ≫ d4 = d8 ≫ Fb.map g1)
    (E4 : Fb.map g3 ≫ d9 = d6 ≫ d10) :
    d7 ≫ d1 ≫ d2 ≫ d3 ≫ d10 = d8 ≫ Fb.map g4 ≫ Fb.map g5 ≫ Fb.map g6 ≫ d9 := by
  calc d7 ≫ d1 ≫ d2 ≫ d3 ≫ d10 = (d7 ≫ (d1 ≫ d2 ≫ d3)) ≫ d10 := by
        simp only [Category.assoc]
    _ = (d7 ≫ (d4 ≫ Fb.map g2 ≫ d6)) ≫ d10 := by rw [E2]
    _ = ((d7 ≫ d4) ≫ Fb.map g2 ≫ d6) ≫ d10 := by simp only [Category.assoc]
    _ = ((d8 ≫ Fb.map g1) ≫ Fb.map g2 ≫ d6) ≫ d10 := by rw [E3]
    _ = (d8 ≫ Fb.map g1 ≫ Fb.map g2) ≫ (d6 ≫ d10) := by simp only [Category.assoc]
    _ = (d8 ≫ Fb.map g1 ≫ Fb.map g2) ≫ (Fb.map g3 ≫ d9) := by rw [← E4]
    _ = (d8 ≫ (Fb.map (g1 ≫ g2) ≫ Fb.map g3)) ≫ d9 := by
        rw [← CategoryTheory.Functor.map_comp Fb g1 g2]
        simp only [Category.assoc]
    _ = d8 ≫ Fb.map (g1 ≫ g2 ≫ g3) ≫ d9 := by
        rw [← CategoryTheory.Functor.map_comp Fb (g1 ≫ g2) g3]
        simp only [Category.assoc]
    _ = d8 ≫ Fb.map (g4 ≫ g5 ≫ g6) ≫ d9 := by rw [E1]
    _ = d8 ≫ Fb.map g4 ≫ Fb.map g5 ≫ Fb.map g6 ≫ d9 := by
        simp only [Category.assoc, CategoryTheory.Functor.map_comp]

/-- Comparisons with the slice extension commute with composition. -/
@[blueprint "coherent_slice_comparison_comp"]
theorem IsCoherentSliceComparison.comp
    {C : Type u} [Category.{v} C] {B : C}
    {F G H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {SF SG SH : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v w'}}
    {hF : SF = sliceExtension F} {hG : SG = sliceExtension G} {hH : SH = sliceExtension H}
    {a : F ⟶ G} {b : G ⟶ H} {A : SF ⟶ SG} {B' : SG ⟶ SH}
    (ha : IsCoherentSliceComparison hF hG a A)
    (hb : IsCoherentSliceComparison hG hH b B') :
    IsCoherentSliceComparison hF hH (a ≫ b) (A ≫ B') := by
  cases hF
  cases hG
  cases hH
  rcases ha with ⟨haCoh, haNat⟩
  rcases hb with ⟨hbCoh, hbNat⟩
  refine ⟨fun R g => ?_, fun R R' f g x => ?_⟩
  · change (inclFibre (F := F) R g ⋙
        ((A.app ⟨op R⟩ ≫ B'.app ⟨op R⟩).toFunctor)) ≅
      ((a.app ⟨op (Over.mk g)⟩ ≫ b.app ⟨op (Over.mk g)⟩).toFunctor ⋙
        inclFibre (F := H) R g)
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (haCoh R g) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (hbCoh R g) ≪≫
      (Functor.associator _ _ _).symm
  · dsimp only []
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let v := fOver.op.toLoc
    let v' := f.op.toLoc
    have hPaste : ∀ {α : Type w'} [Category.{w} α]
        {β : Type (max u v w')} [Category.{max v w} β]
        {γ : Type w'} [Category.{w} γ]
        {δ : Type (max u v w')} [Category.{max v w} δ]
        {ε : Type (max u v w')} [Category.{max v w} ε]
        {ζ : Type w'} [Category.{w} ζ]
        (F1 : α ⥤ β) (F2 : β ⥤ δ) (F3 : δ ⥤ ε) (F4 : α ⥤ γ) (F5 : γ ⥤ δ) (F6 : γ ⥤ ζ)
        (F7 : ζ ⥤ ε) {e1 : F1 ⋙ F2 ≅ F4 ⋙ F5} {e2 : F5 ⋙ F3 ≅ F6 ⋙ F7} (x : α),
        (((F1.associator F2 F3).symm ≪≫ Functor.isoWhiskerRight e1 F3 ≪≫
            F4.associator F5 F3 ≪≫ Functor.isoWhiskerLeft F4 e2 ≪≫
            (F4.associator F6 F7).symm).hom).app x =
          F3.map (e1.hom.app x) ≫ e2.hom.app (F4.obj x) := by
      intro α _ β _ γ _ δ _ ε _ ζ _ F1 F2 F3 F4 F5 F6 F7 e1 e2 x
      simp
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_inv_app a b v x
    have hcomp' := Pseudofunctor.StrongTrans.comp_naturality_inv_app A B' v'
      ((inclFibre (F := F) R g).obj x)
    have hANat := haNat R R' f g x
    have hBNat := hbNat R R' f g ((a.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
    dsimp only [] at hANat hBNat
    rw [hcomp, hcomp']
    erw [hPaste (inclFibre (F := F) R g) (A.app ⟨op R⟩).toFunctor (B'.app ⟨op R⟩).toFunctor
        (a.app ⟨op (Over.mk g)⟩).toFunctor (inclFibre (F := G) R g)
        (b.app ⟨op (Over.mk g)⟩).toFunctor (inclFibre (F := H) R g) x,
      hPaste (inclFibre (F := F) R' (f ≫ g)) (A.app ⟨op R'⟩).toFunctor
        (B'.app ⟨op R'⟩).toFunctor
        (a.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor (inclFibre (F := G) R' (f ≫ g))
        (b.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor (inclFibre (F := H) R' (f ≫ g))
        ((F.map v).toFunctor.obj x)]
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    erw [← CategoryTheory.Functor.comp_map,
      ← CategoryTheory.Functor.comp_map,
      Category.assoc
        ((B'.naturality v').inv.toNatTrans.app
          ((A.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x)))
        ((B'.app ⟨op R'⟩).toFunctor.map
          ((A.naturality v').inv.toNatTrans.app ((inclFibre (F := F) R g).obj x)))
        _,
      CategoryTheory.Functor.comp_map (A.app ⟨op R'⟩).toFunctor (B'.app ⟨op R'⟩).toFunctor
        ((eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g)
          (Over.homMk (U := Over.mk (f ≫ g)) (V := Over.mk g) f rfl) x).symm).hom)]
    exact compCoherencePaste (B'.app ⟨op R'⟩).toFunctor hANat hBNat
      ((B'.naturality v').inv.toNatTrans.naturality ((haCoh R g).hom.app x))
      ((hbCoh R' (f ≫ g)).hom.naturality ((a.naturality v).inv.toNatTrans.app x))

end HodgeAtoms.Stack
