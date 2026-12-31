module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The morphism from any stack in groupoids to the stack of the terminal scheme
`Spec ℤ`, constant at the unique point of each fibre. -/
noncomputable def toTerminalSchemeStack {X : StackInGroupoids.{u}} :
    StackInGroupoids.Hom X (schemeStack (Spec (.of (ULift.{u} ℤ)))) :=
  (show X.toSchPseudofunctor.StrongTrans
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj (Spec (.of (ULift.{u} ℤ))))) from
    { app a := Functor.toCatHom
        { obj _ := ⟨⟨AlgebraicGeometry.specULiftZIsTerminal.from a.as.unop⟩⟩
          map _ := 𝟙 _
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality f := Cat.Hom.isoMk (NatIso.ofComponents
        (fun _ => CategoryTheory.Pseudofunctor.ofPresheaf.isoMk
          (AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _))
        (fun _ => Subsingleton.elim _ _))
      naturality_naturality _ := by ext; exact Subsingleton.elim _ _
      naturality_id _ := by ext; exact Subsingleton.elim _ _
      naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ })

end HodgeAtoms.Stack
