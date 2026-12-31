module

public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The underlying morphism of `masterExceptionalProj` is the composite of the
exceptional `comapIso` homomorphism with the second pullback projection. -/
theorem masterExceptionalProj_left {B : Scheme} (X : Over B) (I : X.left.IdealSheafData) :
    (masterExceptionalProj X I).left =
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι := by
  rfl

end HodgeAtoms
