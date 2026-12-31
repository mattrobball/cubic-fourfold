module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁

/-- Strictness on morphisms and coherence for a given object formula on summands. -/
def CoherentSummands {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : F.StrongTrans G)
    (β : (sliceExtension F).StrongTrans (sliceExtension G))
    (hObj : ∀ (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (β.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x) =
        SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) : Prop :=
  ∃ hMap : ∀ (T : C) (g : T ⟶ S) (x y : F.obj ⟨op (Over.mk g)⟩) (f : x ⟶ y),
    HEq ((β.app ⟨op T⟩).toFunctor.map ((inclFibre (F := F) T g).map f))
      ((inclFibre (F := G) T g).map ((α.app ⟨op (Over.mk g)⟩).toFunctor.map f)),
    SummandStrictBaseChange α β (fun T g => Functor.hext (hObj T g) (hMap T g))

/-- The componentwise form and the functor form of coherent strictness agree. -/
theorem coherentSummands_iff {C : Type u₁} [Category.{v₁} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (α : F.StrongTrans G)
    (β : (sliceExtension F).StrongTrans (sliceExtension G))
    (hObj : ∀ (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (β.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk g x) =
        SliceExtension.mk g ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) :
    CoherentSummands α β hObj ↔
    ∃ (hFun : ∀ (T : C) (g : T ⟶ S),
      ((inclFibre (F := F) T g) ⋙ (β.app ⟨op T⟩).toFunctor) =
        (((α.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := G) T g))), SummandStrictBaseChange α β hFun := by
  constructor
  · rintro ⟨hMap, h⟩
    exact ⟨fun T g => Functor.hext (hObj T g) (hMap T g), h⟩
  · rintro ⟨hFun, h⟩
    refine ⟨?_, h⟩
    intro T g x y f
    exact (conj_eqToHom_iff_heq _ _ (Functor.congr_obj (hFun T g) x)
      (Functor.congr_obj (hFun T g) y)).1 (Functor.congr_hom (hFun T g) f)

end HodgeAtoms.Stack
