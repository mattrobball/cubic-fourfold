module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The functor on total categories induced by a morphism `p : StackOver.Hom 𝒳 𝒴`. -/
noncomputable def toBigFppfFunctor (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    ToBigFppfObj B S hS 𝒳 ⥤ ToBigFppfObj B S hS 𝒴 where
  obj a :=
    { base := a.base
      fiber := (p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber
      str_eq := (p.str_app a.base.left.obj a.fiber).trans a.str_eq }
  map {a b} f :=
    { base := f.base
      fiber :=
        (p.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
          (Cat.Hom.toNatIso (p.left.naturality f.base.left.hom.op.toLoc)).hom.app b.fiber }
  map_id a := by
    let pL : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor := p.left
    let F := Pseudofunctor.CoGrothendieck.map pL
    let a' : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor := ⟨a.base.left.obj, a.fiber⟩
    have hfib : ∀ {u v : F.obj a' ⟶ F.obj a'} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext rfl ?_
    dsimp only
    rw [toBigFppfObj_id_fiber, toBigFppfObj_id_fiber]
    exact hfib (F.map_id a')
  map_comp {a b c} f g := by
    let pL : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor := p.left
    let F := Pseudofunctor.CoGrothendieck.map pL
    let a' : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor := ⟨a.base.left.obj, a.fiber⟩
    let b' : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor := ⟨b.base.left.obj, b.fiber⟩
    let c' : Pseudofunctor.CoGrothendieck 𝒳.X.toSchPseudofunctor := ⟨c.base.left.obj, c.fiber⟩
    let f' : a' ⟶ b' := ⟨f.base.left.hom, f.fiber⟩
    let g' : b' ⟶ c' := ⟨g.base.left.hom, g.fiber⟩
    have hfib : ∀ {u v : F.obj a' ⟶ F.obj c'} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext rfl ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber, toBigFppfObj_comp_fiber]
    exact hfib (F.map_comp f' g')

/-- `toBigFppfFunctor` strictly commutes with the projection to `BigFppfOver B S hS`. -/
theorem toBigFppfFunctor_comp_proj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    toBigFppfFunctor B S hS p ⋙ toBigFppfProj B S hS 𝒴 = toBigFppfProj B S hS 𝒳 :=
  toBigFppfProj_comp_eq B S hS (toBigFppfFunctor B S hS p) (fun _ => rfl)
    (fun {a b} f => by
      change f.base = 𝟙 a.base ≫ f.base ≫ 𝟙 b.base
      simp only [Category.id_comp, Category.comp_id])

/-- The 1-morphism in `CatFiberedInGroupoids (BigFppfOver B S hS)` induced by a morphism
`p : StackOver.Hom 𝒳 𝒴`. -/
@[blueprint "def.stack_layer.stacks_bridge.to_big_fppf_map"]
noncomputable def toCatFiberedInGroupoidsMap (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    toCatFiberedInGroupoids B S hS 𝒳 ⟶ toCatFiberedInGroupoids B S hS 𝒴 :=
  toCatFiberedInGroupoids_mkHom B S hS (toBigFppfFunctor B S hS p)
    (toBigFppfFunctor_comp_proj B S hS p)

/-- `toCatFiberedInGroupoidsMap` preserves identity morphisms strictly. -/
theorem toCatFiberedInGroupoidsMap_id (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) :
    toCatFiberedInGroupoidsMap B S hS (𝟙 (StackOver.toOver 𝒳) : StackOver.Hom 𝒳 𝒳) =
      𝟙 (toCatFiberedInGroupoids B S hS 𝒳) := by
  rw [toCatFiberedInGroupoidsMap, ← toCatFiberedInGroupoids_mkHom_id B S hS 𝒳]
  apply toCatFiberedInGroupoids_mkHom_congr
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {a b} f => ?_)
  change (toBigFppfFunctor B S hS (𝟙 (StackOver.toOver 𝒳))).map f = 𝟙 a ≫ f ≫ 𝟙 b
  rw [Category.id_comp, Category.comp_id]
  refine ToBigFppfHom.ext rfl ?_
  let fFiber : a.fiber ⟶
      (𝒳.X.toSchPseudofunctor.map f.base.left.hom.op.toLoc).toFunctor.obj b.fiber := f.fiber
  change ((Pseudofunctor.StrongTrans.id 𝒳.X.toSchPseudofunctor).app _).toFunctor.map fFiber ≫
      (Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.id 𝒳.X.toSchPseudofunctor).naturality
        f.base.left.hom.op.toLoc)).hom.app b.fiber =
    fFiber ≫ 𝟙 _
  simp [Pseudofunctor.StrongTrans.id, Cat.Hom.toNatIso]

/-- `toCatFiberedInGroupoidsMap` preserves composition strictly. -/
theorem toCatFiberedInGroupoidsMap_comp (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) (q : StackOver.Hom 𝒴 𝒵) :
    toCatFiberedInGroupoidsMap B S hS
        (CategoryStruct.comp (X := StackOver.toOver 𝒳) (Y := StackOver.toOver 𝒴)
          (Z := StackOver.toOver 𝒵) p q) =
      toCatFiberedInGroupoidsMap B S hS p ≫ toCatFiberedInGroupoidsMap B S hS q := by
  rw [toCatFiberedInGroupoidsMap, toCatFiberedInGroupoidsMap, toCatFiberedInGroupoidsMap,
    ← toCatFiberedInGroupoids_mkHom_comp]
  apply toCatFiberedInGroupoids_mkHom_congr
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {a b} f => ?_)
  change (toBigFppfFunctor B S hS
      (CategoryStruct.comp (X := StackOver.toOver 𝒳) (Y := StackOver.toOver 𝒴)
        (Z := StackOver.toOver 𝒵) p q)).map f =
    𝟙 _ ≫ (toBigFppfFunctor B S hS q).map ((toBigFppfFunctor B S hS p).map f) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  refine ToBigFppfHom.ext rfl ?_
  let pL : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor := p.left
  let qL : 𝒴.X.toSchPseudofunctor.StrongTrans 𝒵.X.toSchPseudofunctor := q.left
  let fFiber : a.fiber ⟶
      (𝒳.X.toSchPseudofunctor.map f.base.left.hom.op.toLoc).toFunctor.obj b.fiber := f.fiber
  change ((Pseudofunctor.StrongTrans.vcomp pL qL).app _).toFunctor.map fFiber ≫
      (Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.vcomp pL qL).naturality
        f.base.left.hom.op.toLoc)).hom.app b.fiber =
    ((qL.app _).toFunctor.map ((pL.app _).toFunctor.map fFiber ≫
        (Cat.Hom.toNatIso (pL.naturality f.base.left.hom.op.toLoc)).hom.app b.fiber) ≫
      (Cat.Hom.toNatIso (qL.naturality f.base.left.hom.op.toLoc)).hom.app
        ((pL.app _).toFunctor.obj b.fiber)) ≫ 𝟙 _
  simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
    Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax, Cat.Hom.toNatIso,
    Category.assoc]

end HodgeAtoms.Stack.StacksBridge
