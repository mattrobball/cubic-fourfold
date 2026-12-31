module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w w'

section BaseChangeQuotient

variable {C C' : Type u} [Category.{v} C] [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {A B : Sheaf J AddCommGrpCat.{w}} {A' B' : Sheaf J' AddCommGrpCat.{w}}

/-- The restriction laws for a specified transport on the underlying torsor presheaves. -/
def VectorBundleQuotientRestrictionWith (K : C' ⥤ C)
    (d : A ⟶ B) (d' : A' ⟶ B') (c₀ : K.op ⋙ A.obj ≅ A'.obj) (c₁ : K.op ⋙ B.obj ≅ B'.obj)
    (hSmall : ∀ U, LocallySmall.{w'} ((abelianQuotientStack J A B d).obj U))
    (hSmall' : ∀ U, LocallySmall.{w'} ((abelianQuotientStack J' A' B' d').obj U))
    (quotientCompare : letI := hSmall; letI := hSmall'
      K.op.toPseudofunctor.comp (Pseudofunctor.shrinkHoms.{w'} (abelianQuotientStack J A B d)) ⟶
        Pseudofunctor.shrinkHoms.{w'} (abelianQuotientStack J' A' B' d'))
    (r : letI := hSmall; letI := hSmall'
      ∀ (U : C') (x : sliceQuotientObjects J A B d (K.obj U)),
        let P := abelianQuotientStack J A B d
        let P' := abelianQuotientStack J' A' B' d'
        let F := ShrinkHoms.functor (P.obj ⟨op (K.obj U)⟩) ⋙
          (quotientCompare.app ⟨op U⟩).toFunctor ⋙ ShrinkHoms.inverse (P'.obj ⟨op U⟩)
        (Over.post K).op ⋙ x.torsor.sheaf.obj ≅ (F.obj x).torsor.sheaf.obj) : Prop :=
  letI := hSmall
  letI := hSmall'
  let P := abelianQuotientStack J A B d
  let P' := abelianQuotientStack J' A' B' d'
  let F (U : C') : P.obj ⟨op (K.obj U)⟩ ⥤ P'.obj ⟨op U⟩ :=
    ShrinkHoms.functor (P.obj ⟨op (K.obj U)⟩) ⋙ (quotientCompare.app ⟨op U⟩).toFunctor ⋙
      ShrinkHoms.inverse (P'.obj ⟨op U⟩)
  ∀ U : C',
    let post : Over U ⥤ Over (K.obj U) := Over.post K
    let F₁ := F U
    let X := sliceQuotientObjects J A B d (K.obj U)

    (∀ (x : X) (W : Over U) (a : (A.over (K.obj U)).obj.obj (op (post.obj W)))
        (u : x.torsor.sheaf.obj.obj (op (post.obj W))),
      (r U x).hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over (K.obj U)) (op (post.obj W))
          (Multiplicative.ofAdd a) • u) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
          (Multiplicative.ofAdd (c₀.hom.app (op W.left) a)) • ((r U x).hom.app (op W) u)) ∧
    (∀ (x : X) (W : Over U) (u : x.torsor.sheaf.obj.obj (op (post.obj W))),
      (F₁.obj x).toB W ((r U x).hom.app (op W) u) =
        c₁.hom.app (op W.left) (x.toB (post.obj W) u)) ∧
    (∀ {x y : X} (f : x ⟶ y) (W : Over U)
        (u : x.torsor.sheaf.obj.obj (op (post.obj W))),
      (F₁.map f).toIso.hom.hom.hom.app (op W) ((r U x).hom.app (op W) u) =
        (r U y).hom.app (op W) (f.toIso.hom.hom.hom.app (op (post.obj W)) u)) ∧
    (∀ {U' : C'} (h : U' ⟶ U) (x : X) (W : Over U'),
      let W₀ := (Over.map h).obj W
      let x' := (QuotientObject.pullbackFunctor J A B d (K.map h)).obj x
      let compare := (ShrinkHoms.inverse (P'.obj ⟨op U'⟩)).map
        ((quotientCompare.naturality h.op.toLoc).hom.toNatTrans.app
          ((ShrinkHoms.functor (P.obj ⟨op (K.obj U)⟩)).obj x))
      let w : post.obj W₀ ⟶ (Over.map (K.map h)).obj ((Over.post K).obj W) :=
        eqToHom (congrArg Over.mk (K.map_comp W.hom h))
      ∀ u : x.torsor.sheaf.obj.obj (op ((Over.map (K.map h)).obj ((Over.post K).obj W))),
        compare.toIso.hom.hom.hom.app (op W) ((r U' x').hom.app (op W) u) =
          (r U x).hom.app (op W₀) (x.torsor.sheaf.obj.map w.op u))

/-- The quotient comparison carries the restricted torsor, equivariant map, and arrows
through the indicated isomorphisms of additive sheaves. -/
@[blueprint "vector_bundle_quotient_restriction"]
def VectorBundleQuotientRestriction (K : C' ⥤ C)
    (d : A ⟶ B) (d' : A' ⟶ B') (c₀ : K.op ⋙ A.obj ≅ A'.obj) (c₁ : K.op ⋙ B.obj ≅ B'.obj)
    (hSmall : ∀ U, LocallySmall.{w'} ((abelianQuotientStack J A B d).obj U))
    (hSmall' : ∀ U, LocallySmall.{w'} ((abelianQuotientStack J' A' B' d').obj U))
    (quotientCompare : letI := hSmall; letI := hSmall'
      K.op.toPseudofunctor.comp (Pseudofunctor.shrinkHoms.{w'} (abelianQuotientStack J A B d)) ⟶
        Pseudofunctor.shrinkHoms.{w'} (abelianQuotientStack J' A' B' d')) : Prop :=
  letI := hSmall
  letI := hSmall'
  let P := abelianQuotientStack J A B d
  let P' := abelianQuotientStack J' A' B' d'
  let F (U : C') : P.obj ⟨op (K.obj U)⟩ ⥤ P'.obj ⟨op U⟩ :=
    ShrinkHoms.functor (P.obj ⟨op (K.obj U)⟩) ⋙ (quotientCompare.app ⟨op U⟩).toFunctor ⋙
      ShrinkHoms.inverse (P'.obj ⟨op U⟩)
  ∃ r : ∀ (U : C') (x : sliceQuotientObjects J A B d (K.obj U)),
      (Over.post K).op ⋙ x.torsor.sheaf.obj ≅
        ((F U).obj x).torsor.sheaf.obj,
    VectorBundleQuotientRestrictionWith K d d' c₀ c₁ hSmall hSmall' quotientCompare r

end BaseChangeQuotient

end HodgeAtoms.Stack
