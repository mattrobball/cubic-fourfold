module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pull_map_inclFibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Naturality of the map of total stacks on the summands of fibres
-/

public section

open CategoryTheory Bicategory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

universe w w' v₁ u₁

namespace HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}

/-- An equation between isomorphisms conjugated by equalities, solved for the middle map. -/
private theorem eq_of_conj {D : Type*} [Category* D] {a b c d : D} (h : a = b) (k : c = d)
    (e : a ≅ c) (m : b ≅ d) (hem : (eqToIso h).symm ≪≫ e ≪≫ eqToIso k = m) :
    ∃ (h' : a = b) (k' : d = c), e.hom = eqToHom h' ≫ m.hom ≫ eqToHom k' := by
  subst h
  subst k
  subst hem
  exact ⟨rfl, rfl, by simp⟩

/-- On the summand of the fibre at the structure map of a test, the naturality isomorphism of the
map of total stacks is the inclusion of that of the given map. -/
theorem sliceExtensionMap_naturality_inclFibre
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} (β : F ⟶ G)
    {T T' : Over S} (f : T' ⟶ T) (y : F.obj ⟨op T⟩) :
    ∃ h₁ h₂, ((sliceExtensionMap β).naturality f.left.op.toLoc).hom.toNatTrans.app
        ((inclFibre (F := F) T.left T.hom).obj y) =
      eqToHom h₁ ≫ (inclFibre (F := G) T'.left T'.hom).map
        ((β.naturality f.op.toLoc).hom.toNatTrans.app y) ≫ eqToHom h₂ := by
  obtain ⟨U, u, rfl⟩ := Over.mk_surjective T
  obtain ⟨U', u', rfl⟩ := Over.mk_surjective T'
  obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective f
  change U' ⟶ U at g
  change g ≫ u = u' at hg
  subst hg
  have h := (summandStrictBaseChange_iff (α := β) (β := sliceExtensionMap β)
    (hFun := fun T g => sliceMap_inclFibre_eq β T g)).1
      (sliceMap_summandStrictBaseChange β _) U' U g u y
  obtain ⟨h₁, h₂, e⟩ := eq_of_conj _ _ _ _ h
  have hl := Pseudofunctor.StrongTrans.naturalityObjIso_hom (sliceExtensionMap β) g.op.toLoc
    (SliceExtension.mk (F := F) u y)
  have hr := Pseudofunctor.StrongTrans.naturalityObjIso_hom β
    (Over.homMk g rfl : Over.mk (g ≫ u) ⟶ Over.mk u).op.toLoc y
  refine ⟨h₁, h₂, hl.symm.trans (e.trans ?_)⟩
  exact congrArg (fun m => eqToHom h₁ ≫ (inclFibre (F := G) U' (g ≫ u)).map m ≫ eqToHom h₂) hr

/-- Restriction of the total stack along a map of tests is, on the summands at the structure maps,
restriction in the given pseudofunctor. -/
theorem exists_inclFibre_restriction
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}) {T T' : Over S} (f : T' ⟶ T) :
    ∃ p : inclFibre (F := F) T.left T.hom ⋙
        ((sliceExtension F).map f.left.op.toLoc).toFunctor ≅
      (F.map f.op.toLoc).toFunctor ⋙ inclFibre (F := F) T'.left T'.hom,
      ∀ x, ∃ hx, p.hom.app x = eqToHom hx := by
  obtain ⟨U, u, rfl⟩ := Over.mk_surjective T
  obtain ⟨U', u', rfl⟩ := Over.mk_surjective T'
  obtain ⟨g, hg, rfl⟩ := Over.homMk_surjective f
  change U' ⟶ U at g
  change g ≫ u = u' at hg
  subst hg
  have ho : ∀ x : F.obj ⟨op (Over.mk u)⟩,
      (inclFibre (F := F) U u ⋙ ((sliceExtension F).map g.op.toLoc).toFunctor).obj x =
        ((F.map (Over.homMk g rfl : Over.mk (g ≫ u) ⟶ Over.mk u).op.toLoc).toFunctor ⋙
          inclFibre (F := F) U' (g ≫ u)).obj x := fun x =>
    (sliceExtension_map_obj (F := F) g (SliceExtension.mk u x)).trans
      (pullObj_mk (F := F) (Over.homMk g rfl : Over.mk (g ≫ u) ⟶ Over.mk u) x).symm
  refine ⟨NatIso.ofComponents (fun x => eqToIso (ho x)) ?_, fun x => ⟨ho x, rfl⟩⟩
  intro x y k
  have hk := Stack.pull_map_inclFibre (F := F) g u k
  refine (congrArg (· ≫ eqToHom (ho y)) hk).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end HodgeAtoms.Stack
