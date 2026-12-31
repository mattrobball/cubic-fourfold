module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_descent
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

set_option backward.isDefEq.respectTransparency false in
/-- Extend an equivalence to a discrete target using summand lifts. -/
theorem sliceSummandDescent
    {C : Type u} [Category.{v} C] {S : C}
    {P H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w,t}}
    {Q D : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v w, max u v t}}
    (e : P.StrongTrans H) (he : ∀ R, (e.app ⟨op R⟩).toFunctor.IsEquivalence)
    (ρ : (sliceExtension H).StrongTrans D)
    (hρ : ∀ R, (ρ.app ⟨op R⟩).toFunctor.IsEquivalence)
    (disc : ∀ R {x y : D.obj ⟨op R⟩}, (x ⟶ y) → x = y)
    (thin : ∀ R {x y : D.obj ⟨op R⟩} (a b : x ⟶ y), a = b)
    (lift : ∀ (R : C) (g : R ⟶ S), P.obj ⟨op (Over.mk g)⟩ → Q.obj ⟨op R⟩)
    (ff : ∀ R g, ∃ L : P.obj ⟨op (Over.mk g)⟩ ⥤ Q.obj ⟨op R⟩,
      (∀ x, L.obj x = lift R g x) ∧ Nonempty L.FullyFaithful)
    (sep : ∀ R g h x y, (lift R g x ⟶ lift R h y) → g = h)
    (cover : ∀ R (y : Q.obj ⟨op R⟩), ∃ g x, Nonempty (lift R g x ≅ y))
    (bc : ∀ {T R : C} (f : T ⟶ R) (g : R ⟶ S) x,
      let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      Nonempty (lift T (f ≫ g) ((P.map p.op.toLoc).toFunctor.obj x) ≅
        (Q.map f.op.toLoc).toFunctor.obj (lift R g x))) :
    ∃ E : Q.StrongTrans D, (∀ R, (E.app ⟨op R⟩).toFunctor.IsEquivalence) ∧
      ∀ R g x, (E.app ⟨op R⟩).toFunctor.obj (lift R g x) =
        (ρ.app ⟨op R⟩).toFunctor.obj
          (SliceExtension.mk g ((e.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
  choose L hL hff using ff
  let V := fun (R : C) (g : R ⟶ S) =>
    (e.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := H) R g ⋙ (ρ.app ⟨op R⟩).toFunctor
  have hv : ∀ R g, Nonempty (V R g).FullyFaithful := by
    intro R g
    letI := he (Over.mk g)
    letI := hρ R
    exact ⟨Functor.FullyFaithful.ofFullyFaithful
      ((e.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := H) R g ⋙
        (ρ.app ⟨op R⟩).toFunctor)⟩
  have sepV : ∀ R g h x y, ((V R g).obj x ⟶ (V R h).obj y) → g = h := by
    intro R g h x y a
    letI := hρ R
    have b := (ρ.app ⟨op R⟩).toFunctor.preimage
      (X := SliceExtension.mk g ((e.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
      (Y := SliceExtension.mk h ((e.app ⟨op (Over.mk h)⟩).toFunctor.obj y)) a
    exact (SliceExtension.mk_g _ _).symm.trans
      ((HodgeAtoms.Stack.SliceExtension.g_eq_of_hom b).trans (SliceExtension.mk_g _ _))
  have coverV : ∀ R (y : D.obj ⟨op R⟩), ∃ g x, Nonempty ((V R g).obj x ≅ y) := by
    intro R y
    letI := hρ R
    let A := (ρ.app ⟨op R⟩).toFunctor
    let z := A.objPreimage y
    let g := SliceExtension.g z
    let p := (SliceExtension.base_eq z).symm ▸ z.1.fiber
    let B := (e.app ⟨op (Over.mk g)⟩).toFunctor
    letI : B.IsEquivalence := he _
    refine ⟨g, B.objPreimage p, ⟨?_⟩⟩
    exact A.mapIso ((inclFibre (F := H) R g).mapIso (B.objObjPreimageIso p) ≪≫
      eqToIso (SliceExtension.mk_eta z)) ≪≫ A.objObjPreimageIso y
  have natV : ∀ {T R : C} (f : T ⟶ R) (g : R ⟶ S) x,
      let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      (V T (f ≫ g)).obj ((P.map p.op.toLoc).toFunctor.obj x) =
        (D.map f.op.toLoc).toFunctor.obj ((V R g).obj x) := by
    intro T R f g x p
    let a := (e.app ⟨op (Over.mk g)⟩).toFunctor.obj x
    have h : SliceExtension.mk (f ≫ g) ((H.map p.op.toLoc).toFunctor.obj a) =
        ((sliceExtension H).map f.op.toLoc).toFunctor.obj (SliceExtension.mk g a) :=
      (pullObj_mk (F := H) p a).trans (sliceExtension_map_obj (F := H) f _).symm
    exact disc T (((ρ.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := H) T (f ≫ g)).map (e.naturalityObjIso p.op.toLoc x).hom ≫
        eqToHom h)) ≫ (ρ.naturalityObjIso f.op.toLoc (SliceExtension.mk g a)).hom)
  have hsep : ∀ R g h x y, ((L R g).obj x ⟶ (L R h).obj y) → g = h := by
    intro R g h x y
    rw [hL, hL]
    exact sep R g h x y
  have hcover : ∀ R (y : Q.obj ⟨op R⟩), ∃ g x, Nonempty ((L R g).obj x ≅ y) := by
    intro R y
    obtain ⟨g, x, i⟩ := cover R y
    exact ⟨g, x, by rw [hL]; exact i⟩
  have hbc : ∀ {T R : C} (f : T ⟶ R) (g : R ⟶ S) x,
      let p : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      Nonempty ((L T (f ≫ g)).obj ((P.map p.op.toLoc).toFunctor.obj x) ≅
        (Q.map f.op.toLoc).toFunctor.obj ((L R g).obj x)) := by
    intro T R f g x p
    rw [hL, hL]
    exact bc f g x
  obtain ⟨E, hE, agree⟩ := summandDescent (P := P) (Q := Q) (D := D)
    L V hff hv hsep sepV hcover coverV disc thin hbc natV
  refine ⟨E, hE, ?_⟩
  intro R g x
  rw [← hL]
  exact agree R g x

end HodgeAtoms.Stack
