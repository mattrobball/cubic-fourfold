module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Let `Y` be a smooth projective complex variety and `x` a rational class of degree `2 * p`.
If the complex image of `x`, placed in degree `2 * p`, lies in the ambient Hodge space `A_Y`,
then `x` is a rational Hodge class of codimension `p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient"]
theorem mem_hodgeClasses_of_lof_mem_ambient (Y : SmoothProjectiveComplexVariety) (p : ℕ)
    (x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * p)).obj (Opposite.op (TopCat.of Y.analyticPoint)))
    (h : DirectSum.of (fun n => ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint)))) (2 * p)
        ((complexCoefficients Y.analyticPoint (2 * p)).1.1 x) ∈ (hodgeClassSpaces Y).1.1) :
    x ∈ HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p) := by
  let _ : ∀ n, Module ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint))) :=
    fun n => Module.compHom _ (algebraMap ℚ ℂ)
  have hspec := (pureHodgeStructureDegree_piece Y p)
  have hA := (hodgeClassSpaces Y).2.1
  obtain ⟨D, hD⟩ : ∃ D : Submodule ℂ ↥((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) (2 * p)).obj
        (Opposite.op (TopCat.of Y.analyticPoint))), (pureHodgeStructureDegree Y p).piece p p =
      Submodule.comap
        (LinearMap.liftBaseChange ℂ (complexCoefficients Y.analyticPoint (2 * p)).1.1) D :=
    ⟨_, hspec⟩
  have key : ∀ y, y ∈ HodgeStructure.Pure.hodgeClasses p
      (pureHodgeStructureDegree Y p) ↔
      (complexCoefficients Y.analyticPoint (2 * p)).1.1 y ∈ D := by
    intro y
    change (1 : ℂ) ⊗ₜ[ℚ] y ∈ (pureHodgeStructureDegree Y p).piece p p ↔ _
    rw [hD, Submodule.mem_comap, LinearMap.liftBaseChange_tmul, one_smul]
  rw [hA] at h
  have hcomp := Submodule.iSup_induction _
    (motive := fun z => z (2 * p) ∈ D) h
    (by
      rintro r _ ⟨w, hw, rfl⟩
      by_cases hrp : r = p
      · subst hrp
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        refine (Submodule.span_le.2 ?_) hw
        rintro _ ⟨y, rfl⟩
        exact (key y.1).1 y.2
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
        exact D.zero_mem)
    (by simp)
    (fun a b ha hb => by simpa using D.add_mem ha hb)
  rw [DirectSum.of_eq_same] at hcomp
  exact (key x).2 hcomp

end HodgeAtoms
