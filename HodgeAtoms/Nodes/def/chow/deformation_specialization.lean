module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.stackDeformationSpecialization_existsUnique

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The specialization map obtained by pullback, lifting through Chow excision,
and supported intersection with the zero fibre. -/
@[blueprint "deformation_specialization"]
def stackDeformationSpecialization {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1) (a : ℤ) :
    rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup D.zero.toStack a :=
  (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose

end HodgeAtoms.Stack
