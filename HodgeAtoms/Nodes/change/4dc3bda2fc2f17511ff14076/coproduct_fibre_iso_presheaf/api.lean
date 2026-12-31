module

public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
import all HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pullback object of a representative has the two corresponding scheme-stack points
and the representative's structural isomorphism. -/
theorem coproductFibreRepObj_def {S T : Scheme.{u}} {X : StackInGroupoids.{u}}
    {a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor}
    {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep a t b) :
    coproductFibreRepObj r =
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm r.1,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm r.2.1, r.2.2⟩ := by
  rfl

end HodgeAtoms.Stack
