module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoCategory
public import StacksFrontier.CategoryTheory.Sites.Descent.RestrictedBaseDescentData
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Objects of the category fibred in groupoids over `BigFppfOver B S hS` associated to a
`StackOver S`. -/
structure ToBigFppfObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) : Type (u + 1) extends
      Pseudofunctor.CoGrothendieck
        ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) where
  /-- Compatibility of the structure map of `fiber` with `base.hom`. -/
  str_eq : 𝒳.str fiber = base.hom.hom

/-- Morphisms are those of the restricted Grothendieck construction on the underlying pairs.
The alias is transparent so callers can use the library constructor and projections directly. -/
abbrev ToBigFppfHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {𝒳 : StackOver S} (a b : ToBigFppfObj B S hS 𝒳) : Type u :=
  Pseudofunctor.CoGrothendieck.Hom
    (F := (Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))
    ⟨a.base, a.fiber⟩ ⟨b.base, b.fiber⟩

/-- Extensionality for morphisms in `ToBigFppfObj B S hS 𝒳`. -/
theorem ToBigFppfHom.ext {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {𝒳 : StackOver S} {a b : ToBigFppfObj B S hS 𝒳} {f g : ToBigFppfHom a b}
    (hb : f.base = g.base)
    (hf : f.fiber = g.fiber ≫ eqToHom (by rw [hb])) : f = g := by
  cases f
  cases g
  cases hb
  simpa using hf

/-- Category structure on `ToBigFppfObj B S hS 𝒳`, matching the contravariant Grothendieck
construction of `𝒳.X.toSchPseudofunctor` restricted to `BigFppfOver B S hS`. -/
noncomputable instance instCategoryToBigFppfObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) : Category.{u} (ToBigFppfObj B S hS 𝒳) where
  Hom a b := ToBigFppfHom a b
  id a := Pseudofunctor.CoGrothendieck.categoryStruct.id a.toCoGrothendieck
  comp f g := Pseudofunctor.CoGrothendieck.categoryStruct.comp f g
  id_comp f := Pseudofunctor.CoGrothendieck.category.id_comp f
  comp_id f := Pseudofunctor.CoGrothendieck.category.comp_id f
  assoc f g h := Pseudofunctor.CoGrothendieck.category.assoc f g h

/-- The projection functor from `ToBigFppfObj B S hS 𝒳` to `BigFppfOver B S hS`. -/
noncomputable def toBigFppfProj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) : ToBigFppfObj B S hS 𝒳 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS where
  obj a := a.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The structure map of a pullback in `StackOver S` is precomposition with the base morphism. -/
theorem str_pullback {S : Scheme.{u}} (𝒳 : StackOver S) {U V : Scheme.{u}} (f : U ⟶ V)
    (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))) :
    𝒳.str ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f ≫ 𝒳.str x := by
  have hnat := (Cat.Hom.toNatIso (𝒳.toBase.naturality f.op.toLoc)).hom.app x
  have hpt := hom_eq (yoneda.obj S) hnat
  exact hpt

/-- The projection `toBigFppfProj` is fibred in groupoids (Stacks 003S). -/
theorem toBigFppfProj_isFiberedInGroupoids (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) :
    (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toBigFppfProj B S hS 𝒳)) where
  exists_lift {V U} f x hx := by
    dsimp [toBigFppfProj] at hx
    subst hx
    let y : ToBigFppfObj B S hS 𝒳 :=
      { base := V
        fiber := (𝒳.X.toSchPseudofunctor.map f.left.hom.op.toLoc).toFunctor.obj x.fiber
        str_eq := by
          rw [str_pullback, x.str_eq]
          have hw : f.left ≫ x.base.hom = V.hom := Over.w f
          exact congrArg (fun k => k.hom) hw }
    let φ : y ⟶ x := show ToBigFppfHom y x from ⟨f, 𝟙 _⟩
    exact ⟨y, φ, Functor.IsHomLift.map φ⟩
  unique_lift {x y z} φ ψ f hf := by
    dsimp [toBigFppfProj] at f hf
    have : IsGroupoid (𝒳.X.toSchPseudofunctor.obj (.mk (op z.base.left.obj))) :=
      𝒳.X.isGroupoid z.base.left.obj
    let A := (𝒳.X.toSchPseudofunctor.map (f ≫ φ.base).left.hom.op.toLoc).toFunctor.obj x.fiber
    let B' := (𝒳.X.toSchPseudofunctor.map f.left.hom.op.toLoc).toFunctor.obj
      ((𝒳.X.toSchPseudofunctor.map φ.base.left.hom.op.toLoc).toFunctor.obj x.fiber)
    let mapCompIso := Cat.Hom.toNatIso
      (((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).mapComp
        φ.base.op.toLoc f.op.toLoc)
    let cHom : A ⟶ B' := mapCompIso.hom.app x.fiber
    let cInv : B' ⟶ A := mapCompIso.inv.app x.fiber
    have hcHI : cHom ≫ cInv = 𝟙 A := mapCompIso.hom_inv_id_app x.fiber
    have hcIH : cInv ≫ cHom = 𝟙 B' := mapCompIso.inv_hom_id_app x.fiber
    let mapPhi :
        (𝒳.X.toSchPseudofunctor.map f.left.hom.op.toLoc).toFunctor.obj y.fiber ⟶ B' :=
      (𝒳.X.toSchPseudofunctor.map f.left.hom.op.toLoc).toFunctor.map φ.fiber
    have : IsIso mapPhi := IsGroupoid.all_isIso mapPhi
    let mapPhiInv := inv mapPhi
    let eqH :
        (𝒳.X.toSchPseudofunctor.map ψ.base.left.hom.op.toLoc).toFunctor.obj x.fiber ⟶ A :=
      eqToHom (congrArg
        (fun k : z.base ⟶ x.base =>
          (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj x.fiber) hf.symm)
    let ψFiber : z.fiber ⟶
        (𝒳.X.toSchPseudofunctor.map ψ.base.left.hom.op.toLoc).toFunctor.obj x.fiber :=
      ψ.fiber
    let χ : z ⟶ y := show ToBigFppfHom z y from
      ⟨f, ψFiber ≫ eqH ≫ cHom ≫ mapPhiInv⟩
    refine ⟨χ, ⟨rfl, ?_⟩, ?_⟩
    · refine ToBigFppfHom.ext hf ?_
      change (ψFiber ≫ eqH ≫ cHom ≫ mapPhiInv) ≫ mapPhi ≫ cInv = ψFiber ≫ eqH
      simp only [mapPhiInv, Category.assoc, IsIso.inv_hom_id_assoc, hcHI, Category.comp_id]
    · rintro χ' ⟨hbase, hcomp⟩
      dsimp [toBigFppfProj] at hbase
      refine ToBigFppfHom.ext hbase ?_
      have hfib : (χ' ≫ φ).fiber = ψ.fiber ≫ eqToHom (by rw [show (χ' ≫ φ).base = ψ.base from
          by rw [hcomp]]) := by
        cases hcomp
        simp
      cases χ' with
      | mk b' fib' =>
        dsimp at hbase
        subst hbase
        change z.fiber ⟶
          (𝒳.X.toSchPseudofunctor.map b'.left.hom.op.toLoc).toFunctor.obj y.fiber at fib'
        change fib' ≫ mapPhi ≫ cInv = ψFiber ≫ eqH at hfib
        simp only [χ, eqToHom_refl, Category.comp_id]
        calc
          fib' = fib' ≫ (mapPhi ≫ mapPhiInv) := by simp [mapPhiInv]
          _ = fib' ≫ mapPhi ≫ (cInv ≫ cHom) ≫ mapPhiInv := by
            rw [hcIH, Category.id_comp]
          _ = ((fib' ≫ mapPhi ≫ cInv) ≫ cHom) ≫ mapPhiInv := by
            simp only [Category.assoc]
          _ = ((ψFiber ≫ eqH) ≫ cHom) ≫ mapPhiInv := by rw [hfib]
          _ = ψFiber ≫ eqH ≫ cHom ≫ mapPhiInv := by simp only [Category.assoc]

/-- The category fibred in groupoids over `BigFppfOver B S hS` associated to `𝒳 : StackOver S`. -/
@[blueprint "def.stack_layer.stacks_bridge.to_big_fppf_cat"]
noncomputable def toCatFiberedInGroupoids (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) :
    Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
  Stacks.CategoryTheory.CatFiberedInGroupoids.mk
    { obj := ToBigFppfObj B S hS 𝒳
      p := toBigFppfProj B S hS 𝒳 }
    (toBigFppfProj_isFiberedInGroupoids B S hS 𝒳)

end HodgeAtoms.Stack.StacksBridge
