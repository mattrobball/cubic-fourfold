module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
import all HodgeAtoms.Nodes.«def».chow.deformation_specialization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The specialization of `x` is the supported intersection with the zero fibre of any class `y` on
the total space whose restriction to the open part is the pullback of `x`. -/
theorem stackDeformationSpecialization_spec {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1) (a : ℤ) :
    let C := D.zero.toStackOver D.total
    let U := (D.zero.openComplement D.total).1
    let i := D.zero.inclusionOver D.total
    let j := (D.zero.openComplement D.total).2
    ∃ (hC : IsSeparatedDMFiniteType C) (hU : IsSeparatedDMFiniteType U)
      (hi : IsProperMorphismDMStacks hC hD i) (hj : IsFlatMorphismDMStacks j.left)
      (hjdim : IsPureRelativeDimensionDMStacks j.left 0),
      let δ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi
        D.parameter ht ⟨C.toBase, D.zero_isFibre⟩ a).exists.choose
      ∀ (x : rationalChowGroup Z.X a) (y : rationalChowGroup D.total.X (a + 1)),
        rationalChowReindex (Int.add_zero (a + 1))
            (rationalChowFlatPullback hU hD j hj 0 hjdim (a + 1) y) =
          rationalChowFlatPullback hU hZ D.openProjection hp 1 hpdim a x →
        stackDeformationSpecialization D hZ hD ht hp hpdim a x = δ y :=
  (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose_spec

/-- The specialization map is the chosen map of the existence-uniqueness theorem: both
satisfy its defining property, hence they are equal by uniqueness. -/
theorem stackDeformationSpecialization_eq_choose {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (hZ : IsSeparatedDMFiniteType Z) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (hp : IsFlatMorphismDMStacks D.openProjection.left)
    (hpdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1) (a : ℤ) :
    stackDeformationSpecialization D hZ hD ht hp hpdim a =
      (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose :=
  (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).unique
    (stackDeformationSpecialization_spec D hZ hD ht hp hpdim a)
    (stackDeformationSpecialization_existsUnique D hZ hD ht hp hpdim a).exists.choose_spec

end HodgeAtoms.Stack
