module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_fibre_public.RelativeCechFibre
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z i

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- The strong transformation induced by `catPower I` from a strong transformation `t`;
it applies `t` coordinatewise, including in its naturality isomorphisms. -/
def relativeCechPowerHom (I : Type i) (t : H ⟶ G) :
    H.comp (catPower I) ⟶ G.comp (catPower I) where
  app a := (catPower I).map (t.app a)
  naturality k := Cat.Hom.isoMk (NatIso.pi (fun _ : I => Cat.Hom.toNatIso (t.naturality k)))
  naturality_naturality := by
    intro a b k l e
    obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    funext i
    let p := (t.naturality k).hom.toNatTrans.app (x i)
    change (t.app b).toFunctor.map (𝟙 _) ≫ p = p ≫ 𝟙 _
    simp
  naturality_id a := by
    ext x
    funext i
    let p := (t.naturality (𝟙 a)).hom.toNatTrans.app (x i)
    let q := (G.mapId a).hom.toNatTrans.app ((t.app a).toFunctor.obj (x i))
    let r := (H.mapId a).hom.toNatTrans.app (x i)
    change p ≫ (q ≫ 𝟙 _) = (t.app a).toFunctor.map (r ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    have h := congrArg (fun k => k.toNatTrans.app (x i)) (t.naturality_id a)
    change p ≫ q = (t.app a).toFunctor.map r ≫ 𝟙 _ ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  naturality_comp {a b c} k l := by
    ext x
    funext i
    let p := (t.naturality (k ≫ l)).hom.toNatTrans.app (x i)
    let q := (G.mapComp k l).hom.toNatTrans.app ((t.app a).toFunctor.obj (x i))
    let r := (H.mapComp k l).hom.toNatTrans.app (x i)
    let s := (t.naturality l).hom.toNatTrans.app ((H.map k).toFunctor.obj (x i))
    let d := (G.map l).toFunctor.map ((t.naturality k).hom.toNatTrans.app (x i))
    change p ≫ (q ≫ 𝟙 _) = (t.app c).toFunctor.map (r ≫ 𝟙 _) ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _
    have h := congrArg (fun m => m.toNatTrans.app (x i)) (t.naturality_comp k l)
    change p ≫ q = (t.app c).toFunctor.map r ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h

/-- The canonical strong transformation from `G` to its `catPower I` composite,
with constant-family components. -/
def relativeCechPowerDiagonal (I : Type i)
    (G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max i w, max i z}) :
    G ⟶ G.comp (catPower I) where
  app a := (Functor.pi' (fun _ : I => 𝟭 (G.obj a))).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro a b k l e
    obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    funext i
    change 𝟙 ((G.map k).toFunctor.obj x) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  naturality_id a := by
    ext x
    funext i
    let p := (G.mapId a).hom.toNatTrans.app x
    change 𝟙 _ ≫ (p ≫ 𝟙 _) = p ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp {a b c} k l := by
    ext x
    funext i
    let p := (G.mapComp k l).hom.toNatTrans.app x
    change 𝟙 _ ≫ (p ≫ 𝟙 _) = p ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (G.map l).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp

/-- The pseudofunctor of indexed lifts along a chart. Its restriction maps pull back
the chosen lifts and their isomorphisms. -/
@[blueprint "relative_cech_level"]
def relativeCechLevel {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}} (I : Type)
    (f : F ⟶ G) (t : H ⟶ G) : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z} :=
  TauCeti.Stack.twoFiberProduct.{z, w} (f ≫ relativeCechPowerDiagonal I G) (relativeCechPowerHom I t)

end HodgeAtoms.Stack
