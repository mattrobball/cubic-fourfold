module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

/-! # 2-cells out of a slice extension

An isomorphism between the restrictions, along a slice inclusion, of two maps out of a slice
extension comes from an isomorphism between the two maps. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "res[" S "," G "]" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) G
local notation "res₁[" S "," f "]" =>
  Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (Over.forget S))) f

/-- Every isomorphism between the restrictions of two maps out of a slice extension is the
restriction of an isomorphism between the two maps. -/
theorem exists_iso_of_sliceInclusion_restriction {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    {g₁ g₂ : sliceExtension F ⟶ V} (e : i ≫ res₁[S,g₁] ≅ i ≫ res₁[S,g₂]) :
    ∃ α : g₁ ≅ g₂, ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
      (α.hom.as.app ⟨op T⟩).toNatTrans.app (fib[i,⟨op (Over.mk g)⟩].obj ξ) =
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ := by
  have hi0 := hi.choose
  -- Every object of the extension is the image of an object over some structure map.
  have ex (T : Scheme.{0}) (x : (sliceExtension F).obj ⟨op T⟩) :
      ∃ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩), x = fib[i,⟨op (Over.mk g)⟩].obj ξ := by
    obtain ⟨g, ξ, h⟩ : ∃ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩), x = (inclFibre T g).obj ξ :=
      ⟨SliceExtension.g (show (totalProj F).Fiber T from x), _,
        (SliceExtension.mk_eta (show (totalProj F).Fiber T from x)).symm⟩
    exact ⟨g, ξ, h.trans (congrArg (fun G => G.obj ξ) (hi0 (Over.mk g))).symm⟩
  -- The given isomorphism commutes with every arrow between such objects.
  have nat {T : Scheme.{0}} {g g' : T ⟶ S} (ξ : F.obj ⟨op (Over.mk g)⟩)
      (ξ' : F.obj ⟨op (Over.mk g')⟩)
      (φ : fib[i,⟨op (Over.mk g)⟩].obj ξ ⟶ fib[i,⟨op (Over.mk g')⟩].obj ξ') :
      fib[g₁,⟨op T⟩].map φ ≫ (e.hom.as.app ⟨op (Over.mk g')⟩).toNatTrans.app ξ' =
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ fib[g₂,⟨op T⟩].map φ := by
    have hg (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) : SliceExtension.g
        (show (totalProj F).Fiber T from fib[i,⟨op (Over.mk g)⟩].obj ξ) = g := by
      rw [hi0 (Over.mk g)]
      rfl
    obtain rfl : g = g' := (hg g ξ).symm.trans
      ((SliceExtension.g_eq_of_hom (show (show (totalProj F).Fiber T from _) ⟶ _ from φ)).trans
        (hg g' ξ'))
    have hfull : fib[i,⟨op (Over.mk g)⟩].Full := by
      rw [hi0 (Over.mk g)]
      exact (inferInstance : (inclFibre T g).Full)
    obtain ⟨ψ, rfl⟩ := hfull.map_surjective φ
    exact (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.naturality ψ
  have hinv {T : Scheme.{0}} (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫
        (e.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ = 𝟙 _ :=
    congrArg (fun t => (t.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) e.hom_inv_id
  have hinv' {T : Scheme.{0}} (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      (e.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ = 𝟙 _ :=
    congrArg (fun t => (t.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) e.inv_hom_id
  -- The components, transported from these objects.
  have comp (T : Scheme.{0}) (x : (sliceExtension F).obj ⟨op T⟩) :
      ∃ k : fib[g₁,⟨op T⟩].obj x ≅ fib[g₂,⟨op T⟩].obj x,
        ∀ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) (φ : x ⟶ fib[i,⟨op (Over.mk g)⟩].obj ξ),
          fib[g₁,⟨op T⟩].map φ ≫ (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ =
            k.hom ≫ fib[g₂,⟨op T⟩].map φ := by
    obtain ⟨g, ξ, rfl⟩ := ex T x
    exact ⟨⟨(e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ,
      (e.inv.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ, hinv g ξ, hinv' g ξ⟩,
      fun g' ξ' φ => nat ξ ξ' φ⟩
  choose k hk using comp
  have hkA {T : Scheme.{0}} (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      (k T (fib[i,⟨op (Over.mk g)⟩].obj ξ)).hom =
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ := by
    have h := hk T _ g ξ (𝟙 _)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    exact (Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _))
  have knat {T : Scheme.{0}} {x y : (sliceExtension F).obj ⟨op T⟩} (φ : x ⟶ y) :
      fib[g₁,⟨op T⟩].map φ ≫ (k T y).hom = (k T x).hom ≫ fib[g₂,⟨op T⟩].map φ := by
    obtain ⟨g, ξ, rfl⟩ := ex T y
    rw [hkA]
    exact hk T x g ξ φ
  let m (T : LocallyDiscrete Scheme.{0}ᵒᵖ) : g₁.app T ≅ g₂.app T :=
    Cat.Hom.isoMk (NatIso.ofComponents (k T.as.unop) (fun φ => knat φ))
  have hm (T : Scheme.{0}) (x : (sliceExtension F).obj ⟨op T⟩) :
      (m ⟨op T⟩).hom.toNatTrans.app x = (k T x).hom := rfl
  refine ⟨Pseudofunctor.StrongTrans.isoMk m ?_, fun T g ξ => hkA g ξ⟩
  rintro ⟨⟨T⟩⟩ ⟨⟨T'⟩⟩ f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  obtain ⟨g, ξ, rfl⟩ := ex T x
  obtain ⟨f⟩ := f
  -- The arrow of schemes over `S` above `f`.
  let f' : Over.mk (f.unop ≫ g) ⟶ Over.mk g := Over.homMk f.unop rfl
  let n := (i.naturality f'.op.toLoc).hom.toNatTrans.app ξ
  have hn : IsIso n := ⟨(i.naturality f'.op.toLoc).inv.toNatTrans.app ξ,
    Cat.Hom.hom_inv_id_toNatTrans_app (i.naturality f'.op.toLoc) _,
    Cat.Hom.inv_hom_id_toNatTrans_app (i.naturality f'.op.toLoc) _⟩
  have he := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app ξ) (e.hom.as.naturality f'.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at he
  have hg₁ : IsIso (fib[g₁,⟨op T'⟩].map n) := inferInstance
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, hm]
  rw [hkA]
  apply (cancel_epi (fib[g₁,⟨op T'⟩].map n)).mp
  have h2 : (k T' (fib[i,⟨op (Over.mk (f.unop ≫ g))⟩].obj
      ((F.map f'.op.toLoc).toFunctor.obj ξ))).hom =
      (e.hom.as.app ⟨op (Over.mk (f.unop ≫ g))⟩).toNatTrans.app
        ((F.map f'.op.toLoc).toFunctor.obj ξ) := hkA (f.unop ≫ g) _
  have h1 := (knat n).trans (congrArg (· ≫ _) h2)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (he.trans (Category.assoc _ _ _))))

end HodgeAtoms.Stack
