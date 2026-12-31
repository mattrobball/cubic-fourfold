module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For integral schemes `A` and `B` over `Spec C` and a dominant morphism `g : A ⟶ B`
over `Spec C`, the existing pullback map on function fields makes `C(A)` an extension of
`C(B)`. This value is `none` when that extension is not finite, and is `some d` when it is
finite, where `d` is its vector-space dimension over `C(B)`. -/
@[blueprint "change.7aac62874a584bfccfa6b6f3"]
noncomputable def finiteFunctionFieldExtensionAlongMorphism
    (C : Type u) [CommRing C] {A B : Scheme.{u}}
    [A.Over (Spec (.of C))] [B.Over (Spec (.of C))]
    [IsIntegral A] [IsIntegral B] (g : A ⟶ B)
    [g.IsOver (Spec (.of C))] [IsDominant g] : Option ℕ := by
  classical
  letI : Algebra B.functionField A.functionField :=
    (g.functionFieldAlgHom C).toRingHom.toAlgebra
  exact if Module.Finite B.functionField A.functionField then
    some (Module.finrank B.functionField A.functionField) else none

end HodgeAtoms
