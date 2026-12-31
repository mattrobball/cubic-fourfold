module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans


namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A functor on absolute fibres is an equivalence if it preserves the structure
map to the base and induces an equivalence on each summand. -/
theorem isEquivalence_of_inclFibre_iso {S W : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (L : (totalProj F).Fiber W ⥤ (totalProj G).Fiber W)
    (m : ∀ g : W ⟶ S, F.obj ⟨op (Over.mk g)⟩ ⥤ G.obj ⟨op (Over.mk g)⟩)
    (hm : ∀ g, (m g).IsEquivalence)
    (d : ∀ g, inclFibre (F := F) W g ⋙ L ≅ m g ⋙ inclFibre (F := G) W g) :
    L.IsEquivalence := by
  have cover {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}} (x : (totalProj H).Fiber W) :
      ∃ (g : W ⟶ S) (q : H.obj ⟨op (Over.mk g)⟩), (inclFibre (F := H) W g).obj q = x :=
    ⟨SliceExtension.g x, _, SliceExtension.mk_eta x⟩
  letI : ∀ g, (m g).IsEquivalence := hm
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun {a b} {f f'} h => ?_⟩
    obtain ⟨g, x, rfl⟩ := cover a
    obtain ⟨k, y, rfl⟩ := cover b
    have hg : g = k := SliceExtension.g_eq_of_hom f
    subst k
    let I := inclFibre (F := F) W g
    haveI : (I ⋙ L).Faithful := Functor.Faithful.of_iso (d g).symm
    obtain ⟨u, rfl⟩ := I.map_surjective f
    obtain ⟨v, rfl⟩ := I.map_surjective f'
    have huv : u = v := (I ⋙ L).map_injective h
    exact congrArg I.map huv
  · refine ⟨fun {a b} f => ?_⟩
    obtain ⟨g, x, rfl⟩ := cover a
    obtain ⟨k, y, rfl⟩ := cover b
    have hg : g = k := SliceExtension.g_eq_of_hom
      (((d g).app x).inv ≫ f ≫ ((d k).app y).hom)
    subst k
    let I := inclFibre (F := F) W g
    haveI : (I ⋙ L).Full := Functor.Full.of_iso (d g).symm
    obtain ⟨u, hu⟩ := (I ⋙ L).map_surjective (X := x) (Y := y) f
    exact ⟨I.map u, hu⟩
  · refine ⟨fun b => ?_⟩
    obtain ⟨g, y, rfl⟩ := cover b
    let x := (m g).objPreimage y
    exact ⟨(inclFibre (F := F) W g).obj x, ⟨(d g).app x ≪≫
      (inclFibre (F := G) W g).mapIso ((m g).objObjPreimageIso y)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extend a fibrewise equivalence between large slice pseudofunctors along
the given inclusions, retaining the comparison with those inclusions. -/
theorem extend_large_slice_equiv {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (m : F ⟶ G) (hm : ∀ T, (m.app T).toFunctor.IsEquivalence)
    (hG : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension G).obj ⟨T⟩))
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {j : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hi : IsSliceInclusion.{1,0,1,1} F i) (hj : IsSliceInclusion.{1,0,1,1} G j) :
    ∃ L : sliceExtension F ⟶ sliceExtension G,
      (∀ W : Scheme.{0}, (L.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
      Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft L ≅ m ≫ j) := by
  obtain ⟨L, ⟨d⟩⟩ := exists_extension_of_sliceInclusion hG hi (m ≫ j)
  refine ⟨L, ?_, ⟨d⟩⟩
  intro W
  apply isEquivalence_of_inclFibre_iso (F := F) (G := G) (W := W) _
    (fun g => (m.app ⟨op (Over.mk g)⟩).toFunctor) (fun g => hm ⟨op (Over.mk g)⟩)
  intro g
  let t := LocallyDiscrete.mk (op (Over.mk g))
  have e : (i.app t).toFunctor ⋙ (L.app ⟨op W⟩).toFunctor ≅
      (m.app t).toFunctor ⋙ (j.app t).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d t)
  dsimp only [t] at e
  rw [hi.1 (Over.mk g), hj.1 (Over.mk g)] at e
  exact e

end HodgeAtoms.Stack
