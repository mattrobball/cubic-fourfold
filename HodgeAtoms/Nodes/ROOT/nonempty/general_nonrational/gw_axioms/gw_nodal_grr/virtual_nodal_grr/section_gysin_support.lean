module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism which is 2-isomorphic to a fiberwise equivalence is a fiberwise equivalence. -/
theorem isFiberwiseEquiv_of_iso {X Y : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom X Y}
    (e : @Iso ((StackInGroupoids.toSchPseudofunctor X) ⟶
        (StackInGroupoids.toSchPseudofunctor Y))
      Pseudofunctor.StrongTrans.homCategory f g)
    (hg : g.IsFiberwiseEquiv) : f.IsFiberwiseEquiv := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have hgT : (g.app (.mk (op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).1 hg T
  have eT : (f.app (.mk (op T))).toFunctor ≅ (g.app (.mk (op T))).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T)))
  exact CategoryTheory.Functor.isEquivalence_of_iso eT.symm

/-- In a 2-Cartesian square whose bottom arrow is a fiberwise equivalence, the top arrow is a
fiberwise equivalence. -/
theorem isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom
    {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) (hb : bottom.IsFiberwiseEquiv) :
    top.IsFiberwiseEquiv := by
  obtain ⟨cell, hcell⟩ := h.exists_lift_isEquivalence
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let X : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op T)
  have hL : (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      right bottom top left cell).app X).toFunctor).IsEquivalence := hcell (op T)
  have hbX : (bottom.app X).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff bottom).1 hb T
  have hF : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom).app X).toFunctor.IsEquivalence :=
    inferInstance
  have hcomp :
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell).app X).toFunctor ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom).app X).toFunctor =
      (top.app X).toFunctor := rfl
  rw [← hcomp]
  infer_instance

end HodgeAtoms.Stack
