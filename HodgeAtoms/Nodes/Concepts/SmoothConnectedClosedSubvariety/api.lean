module

public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
import all HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A smooth connected source of a closed immersion over the complex numbers
defines a smooth connected closed subvariety. -/
theorem SmoothConnectedClosedSubvariety.of_isClosedImmersion
    {X Z : Scheme.{0}} {fX : X ⟶ Spec (CommRingCat.of ℂ)}
    {i : Z ⟶ X} {fZ : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsIntegral X] [IsSeparated fX] [FiniteType fX]
    [IsIntegral Z] [IsSeparated fZ] [FiniteType fZ]
    [IsClosedImmersion i] [ConnectedSpace Z] [Smooth fZ] (h : i ≫ fX = fZ) :
    SmoothConnectedClosedSubvariety fX i fZ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h, inferInstance, inferInstance⟩

end HodgeAtoms
