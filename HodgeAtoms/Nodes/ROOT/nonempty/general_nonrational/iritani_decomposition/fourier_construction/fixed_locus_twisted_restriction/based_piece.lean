module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)



/-- The arrows of a component over a common absolute cotangent complex
`X`, with obstruction map from the dual of the specified sections `B`. -/
structure BigJFixedBasedPiece {Q : StackInGroupoids.{0}} (X B : D[Q]) where
  G : D[Q]
  P : D[Q]
  p : X ⟶ G
  t : G ⟶ P
  m : P ⟶ X⟦(1 : ℤ)⟧
  l : G ⟶ G
  ψ : complexDual B ⟶ G

end HodgeAtoms.Stack
