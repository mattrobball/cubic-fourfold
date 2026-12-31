module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.AlgebraicGeometry.Stack.Yoneda

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

public noncomputable section

/-- The canonical map from any stack to the stack of the terminal scheme `Spec Z`. -/
def toSchemeStackTerminal (S : StackInGroupoids.{u}) :
    S.toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of (ULift.{u} ℤ)))).toSchPseudofunctor :=
  let base : (TauCeti.Stack.terminal : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}) ⟶
      (schemeStack (Spec (CommRingCat.of (ULift.{u} ℤ)))).toSchPseudofunctor :=
    { app := fun a =>
        ({ obj := fun _ => (⟨⟨specULiftZIsTerminal.from a.as.unop⟩⟩ :
            (schemeStack (Spec (CommRingCat.of (ULift.{u} ℤ)))).toSchPseudofunctor.obj a)
           map := fun _ => 𝟙 _ } :
          TauCeti.Stack.terminal.obj a ⥤
            (schemeStack (Spec (CommRingCat.of (ULift.{u} ℤ)))).toSchPseudofunctor.obj a).toCatHom
      naturality := fun {a b} f => by
        apply Cat.Hom.isoMk
        refine NatIso.ofComponents (fun x => ?_) ?_
        · apply eqToIso
          apply (Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (Spec (CommRingCat.of (ULift.{u} ℤ))))
            (op b.as.unop)).injective
          exact specULiftZIsTerminal.hom_ext _ _
        · intro x y h
          exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
      naturality_naturality := fun {a b} {f g} η => by
        ext x
        exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
      naturality_id := fun a => by
        ext x
        exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _
      naturality_comp := fun f g => by
        ext x
        exact HodgeAtoms.uliftDiscrete_hom_subsingleton _ _ }
  Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.terminal.lift S.toSchPseudofunctor) base

/-- The stack `S`, viewed as a stack over the terminal scheme `Spec Z`. This transparent
abbreviation is needed so that the fibre type of `stackOverTerminal S` reduces to that of `S`. -/
abbrev stackOverTerminal (S : StackInGroupoids.{u}) :
    StackOver (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
  ⟨S, toSchemeStackTerminal S⟩

/-- The structure map of `stackOverTerminal S` is the unique map to the terminal scheme. -/
theorem stackOverTerminal_str (S : StackInGroupoids.{u}) {T : Scheme.{u}}
    (x : S.toSchPseudofunctor.obj ⟨op T⟩) :
    (stackOverTerminal S).str x = specULiftZIsTerminal.from T := by
  rfl

/-- The fibre object over a scheme associated by 2-Yoneda to a morphism of stacks. -/
def yonedaObj (S : StackInGroupoids.{u}) {T : Scheme.{u}}
    (q : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    S.toSchPseudofunctor.obj ⟨op T⟩ :=
  (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T S).functor.obj q

/-- A morphism from a scheme stack to a stack gives an object of the big fppf fibred
category over the terminal scheme. -/
def toBigFppfObjOfSchemeMap
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u}) {T : Scheme.{u}} (hT : B.Contains T)
    (q : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    StacksBridge.ToBigFppfObj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) where
  base := Stacks.AlgebraicGeometry.siteObject B
    (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 hT (specULiftZIsTerminal.from T)
  fiber := yonedaObj S q
  str_eq := by
    change (stackOverTerminal S).str (yonedaObj S q) = specULiftZIsTerminal.from T
    exact stackOverTerminal_str S (yonedaObj S q)

end

end HodgeAtoms.Stack
