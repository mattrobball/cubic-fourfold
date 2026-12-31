module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

public section

open CategoryTheory Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

@[blueprint "projective_space_basechange_closed_immersion"]
theorem projectiveSpace_basechange_closedImmersion
    {Y T : Scheme.{u}} (i : Y ⟶ T) (hi : IsClosedImmersion i) (d : ℕ) :
    IsClosedImmersion
      (pullback.map
        (terminal.from Y)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule
          (Fin (d + 1)) (ULift.{u} ℤ))))
        (terminal.from T)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule
          (Fin (d + 1)) (ULift.{u} ℤ))))
        i
        (𝟙 _)
        (𝟙 _)
        (by apply Subsingleton.elim)
        (by apply Subsingleton.elim) :
        ProjectiveSpace (Fin (d + 1)) Y ⟶ ProjectiveSpace (Fin (d + 1)) T) := by
  let P : Scheme.{u} :=
    Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift.{u} ℤ))
  have houter :
      IsPullback
        (pullback.map (terminal.from Y) (terminal.from P)
            (terminal.from T) (terminal.from P) i (𝟙 _) (𝟙 _)
            (by apply Subsingleton.elim) (by apply Subsingleton.elim) ≫
          pullback.snd (terminal.from T) (terminal.from P))
        (pullback.fst (terminal.from Y) (terminal.from P))
        (terminal.from P)
        (i ≫ terminal.from T) := by
    have htop :
        pullback.map (terminal.from Y) (terminal.from P)
            (terminal.from T) (terminal.from P) i (𝟙 _) (𝟙 _)
            (by apply Subsingleton.elim) (by apply Subsingleton.elim) ≫
          pullback.snd (terminal.from T) (terminal.from P) =
        pullback.snd (terminal.from Y) (terminal.from P) := by
      simp [pullback.map]
    have hbot : i ≫ terminal.from T = terminal.from Y := Subsingleton.elim _ _
    rw [htop, hbot]
    exact (IsPullback.of_hasPullback (terminal.from Y) (terminal.from P)).flip
  have hright :
      IsPullback
        (pullback.snd (terminal.from T) (terminal.from P))
        (pullback.fst (terminal.from T) (terminal.from P))
        (terminal.from P)
        (terminal.from T) :=
    (IsPullback.of_hasPullback (terminal.from T) (terminal.from P)).flip
  have hpb :
      IsPullback
        (pullback.map (terminal.from Y) (terminal.from P)
          (terminal.from T) (terminal.from P) i (𝟙 _) (𝟙 _)
          (by apply Subsingleton.elim) (by apply Subsingleton.elim))
        (pullback.fst (terminal.from Y) (terminal.from P))
        (pullback.fst (terminal.from T) (terminal.from P))
        i :=
    IsPullback.of_right houter (by simp [pullback.map]) hright
  exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback hpb.flip hi

end HodgeAtoms
