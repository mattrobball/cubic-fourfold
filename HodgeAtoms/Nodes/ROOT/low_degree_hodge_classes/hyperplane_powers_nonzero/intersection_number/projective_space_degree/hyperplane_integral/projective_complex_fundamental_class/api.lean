module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class

public section

open AlgebraicTopology TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Z'" => ModuleCat.of ℤ (ULift ℤ : Type)
local notation "Euc" n => EuclideanSpace ℂ (Fin n)

/-- Canonical equation for `projectiveComplexFundamentalClass (m + 1)`: it is the
fundamental class of the reindexed complex manifold orientation in the Euclidean
complex model. -/
theorem projectiveComplexFundamentalClass_succ (m : ℕ) :
    projectiveComplexFundamentalClass (m + 1) =
      let Φ := (EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.toDiffeomorph
      letI : ChartedSpace (Euc (m + 1)) (CP (m + 1)) :=
        Φ.toHomeomorph.chartedSpaceComp (CP (m + 1))
      letI hComplex : IsManifold 𝓘(ℂ, Euc (m + 1)) 1 (CP (m + 1)) :=
        (Φ.isManifold_chartedSpaceComp (CP (m + 1))).of_le (by simp)
      letI : InnerProductSpace ℝ (Euc (m + 1)) := InnerProductSpace.complexToReal
      letI : IsManifold 𝓘(ℝ, Euc (m + 1)) 1 (CP (m + 1)) :=
        hComplex.restrictScalars ℝ
      let o := complexManifoldOrientation (Euc (m + 1)) (CP (m + 1))
      let o' := o.reindex (finCongr (by rw [finrank_euclideanSpace_fin]; omega :
        2 * Module.finrank ℂ (Euc (m + 1)) = (2 * m + 1) + 1))
      (o'.toHomologicalOrientation (by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega)).fundamentalClass (by
        rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega) := by
  rfl

/-- In dimension zero the projective fundamental class is the positive class of `[1]`. -/
theorem projectiveComplexFundamentalClass_zero :
    projectiveComplexFundamentalClass 0 =
      let p : CP 0 := Projectivization.mk ℂ (fun _ => 1) (by
        intro h
        simpa using congrFun h (0 : Fin 1))
      singularHomology₀Section Z' (X := TopCat.of (CP 0)) p (ULift.up 1) := by
  rfl

end HodgeAtoms
