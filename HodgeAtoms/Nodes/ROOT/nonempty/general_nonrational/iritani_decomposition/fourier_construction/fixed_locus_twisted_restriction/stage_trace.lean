module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_smul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients

public section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- Integration over the Borel base reads the top component of every virtual
pushforward by pairing the insertion with the original rational cycle. -/
theorem bigJFixed_stage_trace (s : ℕ)
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s)) :
    ∃ tr : borelStageFamily PUnit s (2 * s) →ₗ[ℂ] ℂ, Function.Injective tr ∧
      ∀ (X : TopCat.{0}) (p : X ⟶ borelApproximation PUnit.{1} s)
        (v : ℕ) (z : Homology ℚ X v) (w : OrdinaryCohomologyRing X ℂ),
      tr ((cohomologyInvTotal
        (virtualBorelPushforward ℂ (2*s) v o p (qToCHomology X v z) w)) (2*s)) =
        mixedKroneckerPairing ℂ X v (w v) z := by
  obtain ⟨tr, hinj, htr⟩ := borelStage_trace_injective s o
  refine ⟨tr, hinj, ?_⟩
  intro X p v z w
  rw [htr, cohomologyInvTotal_apply, mixedKroneckerPairing_apply, rationalToKHomology_complex_apply]
  have hc := tauCap_capFundamentalClass_modelFun ℂ (2*s) 0 (Nat.add_zero (2*s)) o
    (cohomologyModelInvFun ℂ (borelApproximation PUnit.{1} s) (2*s)
      (virtualBorelPushforward ℂ (2*s) v o p (qToCHomology X v z) w (2*s)))
  have h := virtualBorelPushforward_top_cap o p (qToCHomology X v z) w
  exact (congrArg (fun u : Homology ℂ (borelApproximation PUnit.{1} s) 0 =>
    (borelApproximation PUnit.{1} s).singularHomology₀ε (ModuleCat.of ℂ ℂ) u) (hc.symm.trans h)).trans
      (kronecker_cap_pushforward p v (qToCHomology X v z) (w v))

end HodgeAtoms
