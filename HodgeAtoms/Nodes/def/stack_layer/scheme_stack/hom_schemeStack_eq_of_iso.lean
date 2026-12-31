module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Two maps into a scheme stack that are isomorphic are equal, because the fibers of a scheme
stack are discrete. -/
theorem hom_schemeStack_eq_of_iso {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    {f f' : StackInGroupoids.Hom X (schemeStack S)}
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) f f') : f = f' := by
  have sub : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a b : (schemeStack S).toSchPseudofunctor.obj V) (u v : a ⟶ b), u = v :=
    fun V a b u v => Discrete.hom_eq (X := a.down) (Y := b.down)
  cases f with
  | mk app nat nn nid ncomp =>
  cases f' with
  | mk app' nat' nn' nid' ncomp' =>
  have happ : app = app' := by
    funext T
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y u => sub _ _ _ _ _)
    have u := (e.hom.as.app T).toNatTrans.app x
    exact ULift.ext (Discrete.ext (Discrete.eq_of_hom
      (X := ((app T).toFunctor.obj x).down) (Y := ((app' T).toFunctor.obj x).down) u))
  subst happ
  have hnat : @nat = @nat' := by
    funext a b g
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact sub _ _ _ _ _
  subst hnat
  rfl

end HodgeAtoms
