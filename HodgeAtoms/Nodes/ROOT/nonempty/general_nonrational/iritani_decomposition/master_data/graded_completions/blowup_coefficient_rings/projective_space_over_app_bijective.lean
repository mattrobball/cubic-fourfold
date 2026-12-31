module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.StructureSheafPushforward

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- The structure morphism of projective `n`-space over an arbitrary scheme `S` induces
bijections on structure-sheaf sections over every open of `S` (`f_*𝒪 = 𝒪_S`). -/
@[blueprint "projective_space_over_app_bijective"]
theorem projectiveSpaceOverAppBijective (n : ℕ) (S : Scheme.{u}) (A : S.Opens) :
    Function.Bijective (((Stacks.AlgebraicGeometry.projectiveSpaceOver n S) ↘ S).app A).hom := by
  haveI : IsIso ((Stacks.AlgebraicGeometry.projectiveSpaceOver n S ↘ S).c) :=
    Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.isIso_c_structureMorphism_projectiveSpaceOver
      n S
  exact (ConcreteCategory.isIso_iff_bijective _).mp (NatIso.isIso_app_of_isIso _ (Opposite.op A))

end HodgeAtoms.BlowupCoefficientRings
