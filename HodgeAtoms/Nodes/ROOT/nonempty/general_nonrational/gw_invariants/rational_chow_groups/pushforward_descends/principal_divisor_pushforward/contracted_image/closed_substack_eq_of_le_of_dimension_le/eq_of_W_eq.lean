module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Two integral closed substacks of the same stack with the same underlying closed substack
are equal. An étale scheme atlas of either is an atlas of the other, so the stored dimensions
agree, and the remaining fields are propositions. -/
theorem integralClosedSubstack_eq_of_W_eq {B : Scheme.{u}} {Y : StackOver B}
    {A C : IntegralClosedSubstack Y} (hW : A.W = C.W) : A = C := by
  obtain ⟨U, p, hEt, hSurj⟩ := C.etaleAtlas_exists
  have hto : C.W.toStack = A.W.toStack :=
    (congrArg ClosedSubstack.toStack hW).symm
  have hdimC : topologicalKrullDim U = C.dimension :=
    C.dimension_eq_atlas U p hEt hSurj
  obtain ⟨pA, hEtA, hSurjA⟩ :
      ∃ pA : StackInGroupoids.Hom (schemeStack U) A.W.toStack,
        IsRepresentableWith (HoldsViaSome @Etale) pA ∧
          IsRepresentableWith (HoldsViaSome @Surjective) pA :=
    hto ▸ ⟨p, hEt, hSurj⟩
  have hdimA : topologicalKrullDim U = A.dimension :=
    A.dimension_eq_atlas U pA hEtA hSurjA
  have hdim : A.dimension = C.dimension := hdimA.symm.trans hdimC
  cases A
  cases C
  cases hW
  cases hdim
  rfl

end HodgeAtoms.Stack
