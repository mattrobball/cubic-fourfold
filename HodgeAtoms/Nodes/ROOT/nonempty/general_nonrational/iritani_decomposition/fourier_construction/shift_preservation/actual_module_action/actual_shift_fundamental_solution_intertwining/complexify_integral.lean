module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

public section

namespace HodgeAtoms

/-- Complexifying a rational cohomology class and then applying the ordinary complex integral
gives the complex image of the rational integral when the top-degree Kronecker pairings agree. -/
@[blueprint "HodgeAtoms.ordinaryComplexIntegral_complexify_of_top"]
theorem ordinaryComplexIntegral_complexify_of_top
    (F : Type) [TopologicalSpace F] [T2Space F]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)
    (h : ∀ y : (TopCat.of F).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) b,
      ((TopCat.of F).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        ℂ b (rationalToComplexCohomology (TopCat.of F) b y)).hom
          (coefficientFundamentalClass ℂ b F o) =
        algebraMap ℚ ℂ
          (((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) ℚ b y).hom
              (coefficientFundamentalClass ℚ b F o)))
    (x : OrdinaryCohomologyRing F ℚ) :
    ordinaryComplexIntegral F b o
        (DirectSum.map (rationalToComplexCohomology (TopCat.of F)) x) =
      algebraMap ℚ ℂ
        (((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ b (x b)).hom
            (coefficientFundamentalClass ℚ b F o)) := by
  induction x using DirectSum.induction_on with
  | zero =>
      simp
  | add x₁ x₂ hx₁ hx₂ =>
      simp [map_add, hx₁, hx₂]
  | of k u =>
      rw [DirectSum.map_of]
      by_cases hk : k = b
      · subst hk
        rw [ordinaryComplexIntegral_of_eq F k o
          (rationalToComplexCohomology (TopCat.of F) k u)]
        rw [DirectSum.of_eq_same]
        exact h u
      · rw [ordinaryComplexIntegral_of_ne F b o hk
          (rationalToComplexCohomology (TopCat.of F) k u)]
        rw [DirectSum.of_eq_of_ne (β := fun j => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j : Type)) k b u (fun h => hk h.symm)]
        simp

end HodgeAtoms
