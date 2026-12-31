module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.seidel_infinity_end_coefficient
public import HodgeAtoms.Nodes.change.fixed_end_borel_descendant_sum
public import HodgeAtoms.Nodes.change.fixed_end_coarse_marked_pullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct MonObj BigOperators Classical

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
set_option quotPrecheck false in
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

/-- Evaluate one end in the full residual two-torus, for either fibre character.
The signed character is used in both the algebraic fixed stack and the pullback of
every fibre insertion. The supplied normal Euler class is in this fibre's coordinates. -/
@[blueprint "seidel_two_torus_end_coefficient"]
def seidelTwoTorusEndCoefficient
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (An(Y.over))] [ContinuousSMul ℂˣ (An(Y.over))]
    (hT : IsSplitTorusOver T) (σ : {σ : G ⟶ G // TauCeti.GroupScheme.IsIsogeny σ})
    (F : Over S) (i : F ⟶ Y.over)
    (fixed : ∀ t : ℂˣ, ∀ x : An(F),
      t • (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)) x =
        (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)) x)
    [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (An(F)) j : Type)]
    (m : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (b : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
    (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
    (infinity : Bool) (twist : ℤ)
    (data : ¬ (d = 0 ∧ m = 0) → ∀ β : representedStableMapNumericalFiber Y d,
      let relabel := TauCeti.SplitTorus.ofLinearMap ℂ
        { toFun := fun (v : ULift Bool → ℤ) (j : ULift (Fin 2)) => v ⟨decide (j.down = 0)⟩
          map_add' := by intro v w; rfl
          map_smul' := by intro c v; rfl }
      let ρ := σ.val ≫ relabel ≫ seidelEndCharacter (-twist)
      let attaching := if infinity then (Fin.last m).castSucc else Fin.last (m+1)
      let inc := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
      Σ R : StableMapFixedPresentation Y T hT (m + 2) β.val.2 ρ,
      let P := stableMapFixedEvaluationPreimage Y T hT (m+2) β.val.2 ρ attaching F inc R
      {D : SeidelStableEndBorelData (forget := P.2.1) (attaching := P.2.2)
            (W := Space(Y.over)) m infinity //
        IsGeometricStableMapFixedEndData Y T hT m β.val.2 ρ F inc b o infinity R D ∧
        ∀ c, ChowCharacterIsogenyNormalization σ.val (fun j => decide (j = 0)) (D.components c).coefficients})
    (normalEuler : HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing (An(F)) ℚ)
    (a : Fin (m+1) → SeidelFibreCohomology twist (An(Y.over))) :
    HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing (An(F)) ℚ := by
  classical
  if h : d = 0 ∧ m = 0 then
    exact fixedBorelMarkedPullback twist
      (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)).hom fixed (a 0)
  else
    refine ∑ β : representedStableMapNumericalFiber Y d, ?_
    let D := (data h β).2.val
    letI := D.finite
    refine fixedEndBorelDescendantSum D.components b (m+1) o ?_ normalEuler D.cotangent infinity
      (fun c => by
        by_cases h : infinity = true
        · have hc := D.invertible c
          have h1 : (if infinity = true then
              IsUnit ((-algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c)
            else IsUnit ((algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c))
              = IsUnit ((-algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c) := ite_eq_left h
          rw [h1] at hc
          have h2 : (if infinity = true then
                -algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                  (MvPolynomial.X false)
              else algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false))
              = -algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false) := ite_eq_left h
          rw [h2]
          exact hc
        · have hc := D.invertible c
          have h1 : (if infinity = true then
              IsUnit ((-algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c)
            else IsUnit ((algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c))
              = IsUnit ((algebraMap (MvPolynomial Bool ℂ)
                  (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false)) ⊗ₜ[ℚ]
                (1 : OrdinaryCohomologyRing
                  (complexAlgebraicSpaceRealization.obj (D.components c).coarse) ℚ)
                - D.cotangent c) := ite_eq_right h
          rw [h1] at hc
          have h2 : (if infinity = true then
                -algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                  (MvPolynomial.X false)
              else algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false))
              = algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false) := ite_eq_right h
          rw [h2]
          exact hc)
    intro c j
    letI : ∀ q : ℕ, Module.Finite ℚ (Cohomology ℚ (complexAlgebraicSpaceRealization.obj
        (D.components c).coarse) q : Type) := D.finiteCohomology c
    exact (D.components c).markedBorelPullback twist (D.marked j) (D.marksFixed c j) (a j)

end HodgeAtoms
