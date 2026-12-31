module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false
local notation "atX(" e "," T "," x ")" => ((e).as.app T).toNatTrans.app x

/-- Over a fibrewise faithful base map, compatibility on the projection
face forces compatibility on the action face by naturality of the base cell. -/
theorem bigJFixed_action_compatibility {X Z W U B : StackInGroupoids.{0}}
    (p a : StackInGroupoids.Hom Z X) (j : StackInGroupoids.Hom W Z)
    (τ : StackInGroupoids.Hom W X) (ep : Cell(W,X;j.vcomp p,τ)) (ea : Cell(W,X;j.vcomp a,τ))
    (w : StackInGroupoids.Hom U W) (k : StackInGroupoids.Hom U Z)
    (r : StackInGroupoids.Hom U X) (c : Cell(U,X;w.vcomp τ,r)) (α : Cell(U,Z;k,w.vcomp j))
    (jp : Cell(U,X;k.vcomp p,r)) (ja : Cell(U,X;k.vcomp a,r))
    (hp : jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c)
    (g : StackInGroupoids.Hom X B) (hg : ∀ T, (g.app T).toFunctor.Faithful)
    (path : Cell(Z,B;p.vcomp g,a.vcomp g))
    (hj : (Pseudofunctor.StrongTrans.associator j p g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g).hom =
      j ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator j a g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ea g).hom)
    (hk : (Pseudofunctor.StrongTrans.associator k p g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) jp g).hom =
      k ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator k a g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ja g).hom) :
    ja = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α a ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w j a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ea ≪≫ c := by
  subst jp
  ext T x
  let y := (w.app T).toFunctor.obj x
  let z := (k.app T).toFunctor.obj x
  let P := (p.app T).toFunctor
  let A := (a.app T).toFunctor
  let G := (g.app T).toFunctor
  let v := atX(α.hom,T,x)
  have h₁ := congrArg (fun h => atX(h,T,y)) hj
  have h₂ := congrArg (fun h => atX(h,T,x)) hk
  change 𝟙 _ ≫ G.map atX(ep.hom,T,y) =
    atX(path.hom,T,(j.app T).toFunctor.obj y) ≫ 𝟙 _ ≫ G.map atX(ea.hom,T,y) at h₁
  change 𝟙 _ ≫ G.map (P.map v ≫ 𝟙 _ ≫ atX(ep.hom,T,y) ≫ atX(c.hom,T,x)) =
    atX(path.hom,T,z) ≫ 𝟙 _ ≫ G.map atX(ja.hom,T,x) at h₂
  have hn : G.map (P.map v) ≫ atX(path.hom,T,(j.app T).toFunctor.obj y) =
      atX(path.hom,T,z) ≫ G.map (A.map v) :=
    (path.hom.as.app T).toNatTrans.naturality v
  change atX(ja.hom,T,x) = A.map v ≫ 𝟙 _ ≫ atX(ea.hom,T,y) ≫ atX(c.hom,T,x)
  have : G.Faithful := hg T
  have hi : IsIso atX(path.hom,T,z) := by
    exact ⟨atX(path.inv,T,z), congrArg (fun h => atX(h,T,z)) path.hom_inv_id,
      congrArg (fun h => atX(h,T,z)) path.inv_hom_id⟩
  apply G.map_injective
  apply (cancel_epi atX(path.hom,T,z)).mp
  erw [Category.id_comp, Category.id_comp] at h₁
  erw [Category.id_comp, Category.id_comp, Category.id_comp, G.map_comp, G.map_comp] at h₂
  erw [Category.id_comp, G.map_comp, G.map_comp, ← h₂, h₁,
    Category.assoc, ← Category.assoc, hn, Category.assoc]
  rfl

end HodgeAtoms.Stack
