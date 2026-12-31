module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- For finitely many section classes the section correlator is additive at any
position in the list of insertions. -/
theorem SeidelVariety.sectionCorrelator_add {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (hfin : {ε | E.IsSectionClass ε sec}.Finite)
    (v w : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (x y : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    E.sectionCorrelator sec (v ++ (x + y) :: w) =
      E.sectionCorrelator sec (v ++ x :: w) + E.sectionCorrelator sec (v ++ y :: w) := by
  classical
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  let X := torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))
  let n := v.length + (w.length + 1)
  let j : Fin n := ⟨v.length, by unfold n; omega⟩
  let u (z : X) (i : Fin n) :=
    E.classes ((v ++ z :: w)[i.val]'(by simp [n]))
  have upd (z : X) : u z = Function.update (u x) j (E.classes z) := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self]
      simp only [u, j, List.getElem_append_right (Nat.le_refl v.length), Nat.sub_self,
        List.getElem_cons_zero]
    rw [Function.update_of_ne hi]
    have ne : i.val ≠ v.length := fun he => hi (Fin.ext he)
    by_cases lt : i.val < v.length
    · simp only [u, List.getElem_append_left lt]
    · have le : v.length ≤ i.val := by omega
      have nz : i.val - v.length ≠ 0 := by omega
      simp only [u, List.getElem_append_right le, List.getElem_cons, dite_eq_right nz]
  let term (z : X) (ε : effectiveNumericalCurveClasses E.variety.structureMap) :=
    if E.IsSectionClass ε sec then torusGromovWitten E.variety E.isLoopTorusAction n ε (u z)
    else 0
  have finite (z : X) : Function.HasFiniteSupport (term z) := by
    apply hfin.subset
    apply Function.support_subset_iff.mpr
    intro ε h
    by_contra hn
    exact h (ite_eq_right (show ¬ E.IsSectionClass ε sec from hn))
  have eqn (z : X) : E.sectionCorrelator sec (v ++ z :: w) = ∑ᶠ ε, term z ε := by
    unfold SeidelVariety.sectionCorrelator
    apply finsum_congr
    intro ε
    unfold term
    split
    · have normalize (m : ℕ) (hm : (v ++ z :: w).length = m) :
          torusGromovWitten E.variety E.isLoopTorusAction (v ++ z :: w).length ε
            (fun i => E.classes ((v ++ z :: w).get i)) =
          torusGromovWitten E.variety E.isLoopTorusAction m ε
            (fun i => E.classes ((v ++ z :: w)[i.val]'(by rw [hm]; exact i.isLt))) := by
        subst m
        rfl
      exact normalize n (by simp [n])
    · rfl
  rw [eqn, eqn, eqn, ← finsum_add_distrib (finite x) (finite y)]
  apply finsum_congr
  intro ε
  unfold term
  split
  · have hadd : E.classes (x + y) = E.classes x + E.classes y :=
      E.classes.toLinearMap.map_add x y
    rw [upd (x + y), hadd, torusGromovWitten_add]
    exact congrArg₂ (· + ·)
      (congrArg (torusGromovWitten E.variety E.isLoopTorusAction n ε) (upd x).symm)
      (congrArg (torusGromovWitten E.variety E.isLoopTorusAction n ε) (upd y).symm)
  · exact (add_zero _).symm

end HodgeAtoms
