module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.classes_smul

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A polynomial in the torus parameters factors out of the last section insertion,
even when finiteness of the set of section classes is unknown. -/
theorem SeidelVariety.sectionCorrelator_smul_last {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))
    (f : MvPolynomial Bool ℂ) :
    letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
    E.sectionCorrelator sec (v ++ [(torusBorelParameterHom Bool
      (SeidelSpace k (ComplexPoint Y.over)) f).val * x]) =
      f * E.sectionCorrelator sec (v ++ [x]) := by
  classical
  let := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  unfold SeidelVariety.sectionCorrelator
  rw [mul_finsum]
  apply finsum_congr
  intro ε
  by_cases h : E.IsSectionClass ε sec
  · rw [ite_eq_left h, ite_eq_left h]
    let X := torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))
    let u (z : X) (i : Fin (v.length + 1)) :=
      E.classes ((v ++ [z])[i.val]'(by simpa using i.isLt))
    have normalize (z : X) (n : ℕ) (hn : (v ++ [z]).length = n) :
        torusGromovWitten E.variety E.isLoopTorusAction (v ++ [z]).length ε
          (fun i => E.classes ((v ++ [z]).get i)) =
        torusGromovWitten E.variety E.isLoopTorusAction n ε
          (fun i => E.classes ((v ++ [z])[i.val]'(by rw [hn]; exact i.isLt))) := by
      subst n
      rfl
    let y := (torusBorelParameterHom Bool (SeidelSpace k (ComplexPoint Y.over)) f).val * x
    rw [normalize y (v.length + 1) (by simp), normalize x (v.length + 1) (by simp)]
    change torusGromovWitten E.variety E.isLoopTorusAction _ ε (u y) =
      f * torusGromovWitten E.variety E.isLoopTorusAction _ ε (u x)
    rw [← torusGromovWitten_smul _ _ _ _ _ (Fin.last v.length) f]
    apply congrArg (torusGromovWitten E.variety E.isLoopTorusAction _ ε)
    funext i
    by_cases hi : i = Fin.last v.length
    · subst i
      rw [Function.update_self]
      have last (z : X) : u z (Fin.last v.length) = E.classes z := by
        unfold u
        simp only [Fin.last, List.getElem_append_right (Nat.le_refl v.length),
          Nat.sub_self, List.getElem_cons_zero]
      rw [last, last]
      exact E.classes_smul f x
    · have lt : i.val < v.length := by
        have ne : i.val ≠ v.length := fun he => hi (Fin.ext he)
        omega
      rw [Function.update_of_ne hi]
      unfold u
      rw [List.getElem_append_left lt, List.getElem_append_left lt]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end HodgeAtoms
