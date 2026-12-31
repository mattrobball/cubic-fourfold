module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Values of a map out of a slice extension

A map out of a slice extension with a given restriction to the slice takes, up to isomorphism, the
values of the restriction. These isomorphisms commute with restriction to other test schemes. -/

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

/-- Two values of a natural map at isomorphic objects, compared with a third object. -/
private theorem comp_eq_of_square {X X' V V' : Type*} [Category* X] [Category* X'] [Category* V]
    [Category* V'] (ρ : X ⥤ X') (v : V ⥤ V') (β : X ⥤ V) (β' : X' ⥤ V')
    (ν : ρ ⋙ β' ⟶ β ⋙ v) {a b : X} (u : a ≅ b) {a' b' : X'} (u' : a' ≅ b')
    (π : b' ⟶ ρ.obj b) {c : V} {c' : V'} (k : β.obj a ⟶ c) (k' : β'.obj a' ⟶ c')
    (δ : c' ⟶ v.obj c)
    (h : k' ≫ δ = (β'.map (u'.hom ≫ π ≫ ρ.map u.inv) ≫ ν.app a) ≫ v.map k) :
    β'.map π ≫ ν.app b ≫ v.map (β.map u.inv ≫ k) = (β'.map u'.inv ≫ k') ≫ δ := by
  have hν : β'.map (ρ.map u.inv) ≫ ν.app a = ν.app b ≫ v.map (β.map u.inv) := ν.naturality u.inv
  rw [Category.assoc, h, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc β' u'.inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% hν]

/-- Let `b` be a map out of the slice extension of `F` whose restriction along the slice inclusion
is identified with `d`. The values of `b` on the objects of `F` are the values of `d`, naturally and
compatibly with restriction. -/
theorem exists_sliceExtension_value {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ res[S,sliceExtension F]} (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    (b : sliceExtension F ⟶ V) (d : F ⟶ res[S,V]) (e : i ≫ res₁[S,b] ≅ d) :
    ∃ (h : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        fib[i,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ)
      (ε : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        fib[b,⟨op T⟩].obj ((inclFibre T g).obj ξ) ⟶ fib[d,⟨op (Over.mk g)⟩].obj ξ),
      (∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩),
        ε T g ξ = fib[b,⟨op T⟩].map (eqToHom (h T g ξ).symm) ≫
          (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ∧
      (∀ (T : Scheme.{0}) (g : T ⟶ S) {ξ ξ' : F.obj ⟨op (Over.mk g)⟩} (ψ : ξ ⟶ ξ'),
        fib[b,⟨op T⟩].map ((inclFibre T g).map ψ) ≫ ε T g ξ' =
          ε T g ξ ≫ fib[d,⟨op (Over.mk g)⟩].map ψ) ∧
      ∀ {T T' : Scheme.{0}} (g : T ⟶ S) (t : T' ⟶ T) (ξ : F.obj ⟨op (Over.mk g)⟩),
        let f : Over.mk (t ≫ g) ⟶ Over.mk g := Over.homMk t rfl
        fib[b,⟨op T'⟩].map (isoP f ξ).hom ≫
            (b.naturality t.op.toLoc).hom.toNatTrans.app ((inclFibre T g).obj ξ) ≫
              (V.map t.op.toLoc).toFunctor.map (ε T g ξ) =
          ε T' (t ≫ g) ((F.map f.op.toLoc).toFunctor.obj ξ) ≫
            (d.naturality f.op.toLoc).hom.toNatTrans.app ξ := by
  obtain ⟨hi0, hi1⟩ := hi
  have h (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      fib[i,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ :=
    congrArg (fun G => G.obj ξ) (hi0 (Over.mk g))
  refine ⟨h, fun T g ξ => fib[b,⟨op T⟩].map (eqToHom (h T g ξ).symm) ≫
    (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ, fun T g ξ => rfl, ?_, ?_⟩
  · intro T g ξ ξ' ψ
    have h1 : (inclFibre T g).map ψ ≫ eqToHom (h T g ξ').symm =
        eqToHom (h T g ξ).symm ≫ fib[i,⟨op (Over.mk g)⟩].map ψ := by
      have h2 := Functor.congr_hom (hi0 (Over.mk g)) ψ
      rw [h2]
      simp
    have h3 : fib[b,⟨op T⟩].map (fib[i,⟨op (Over.mk g)⟩].map ψ) ≫
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ' =
        (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ fib[d,⟨op (Over.mk g)⟩].map ψ :=
      (e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.naturality ψ
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h3
  · intro T T' g t ξ f
    have h1 : (e.hom.as.app ⟨op (Over.mk (t ≫ g))⟩).toNatTrans.app
          ((F.map f.op.toLoc).toFunctor.obj ξ) ≫ (d.naturality f.op.toLoc).hom.toNatTrans.app ξ =
        ((i ≫ res₁[S,b]).naturality f.op.toLoc).hom.toNatTrans.app ξ ≫
          (V.map t.op.toLoc).toFunctor.map
            ((e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) :=
      congrArg (fun m => m.toNatTrans.app ξ) (e.hom.as.naturality f.op.toLoc)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hi1 f ξ] at h1
    exact comp_eq_of_square ((sliceExtension F).map t.op.toLoc).toFunctor
      (V.map t.op.toLoc).toFunctor fib[b,⟨op T⟩] fib[b,⟨op T'⟩]
      (b.naturality t.op.toLoc).hom.toNatTrans (eqToIso (h T g ξ))
      (eqToIso (h T' (t ≫ g) ((F.map f.op.toLoc).toFunctor.obj ξ))) (isoP f ξ).hom _ _ _ h1

end HodgeAtoms.Stack
