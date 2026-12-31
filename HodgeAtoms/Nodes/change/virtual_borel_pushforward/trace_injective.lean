module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
public import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph

public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Integration on the top degree of the finite Borel model of a point is injective. -/
theorem borelStage_trace_injective (s : ℕ)
    [T2Space (borelApproximation PUnit.{1} s)] [CompactSpace (borelApproximation PUnit.{1} s)]
    [ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit.{1} s)]
    (o : TauCeti.HomologicalOrientation (borelApproximation PUnit.{1} s) (Fin (2 * s) → ℝ) (2 * s)) :
    ∃ tr : borelStageFamily PUnit s (2 * s) →ₗ[ℂ] ℂ, Function.Injective tr ∧
      ∀ x, tr x = (borelApproximation PUnit s).singularHomology₀ε (ModuleCat.of ℂ ℂ)
        (capFundamentalClass ℂ (2*s) (borelApproximation PUnit s) o (2*s) 0 rfl
          (cohomologyModelFun ℂ (borelApproximation PUnit s) (2*s) x)) := by
  let B := borelApproximation PUnit.{1} s
  have e : ↥B ≃ₜ TauCeti.ComplexProjectiveSpace s :=
    IsHomeomorph.homeomorph _ (finiteModelProjectiveProjection_point_isHomeomorph s)
  have : PathConnectedSpace ↥B := e.symm.pathConnectedSpace
  let ε := (B.singularHomology₀ε (ModuleCat.of ℂ ℂ)).hom
  have he : Function.Injective ε := by
    let x : B := Classical.arbitrary B
    have h := TauCeti.singularHomology₀ε_singularHomology₀Section
      (X := B) (ModuleCat.of ℂ ℂ) x
    refine Function.LeftInverse.injective (g := (TauCeti.singularHomology₀Section
      (X := B) (ModuleCat.of ℂ ℂ) x).hom) ?_
    intro z
    exact congrArg (fun f : Homology ℂ B 0 ⟶ Homology ℂ B 0 => f.hom z) h
  refine ⟨ε.comp ((capFundamentalClass ℂ (2*s) B o (2*s) 0 rfl).comp
    (cohomologyModelFun ℂ B (2*s))), ?_, ?_⟩
  · exact he.comp ((capFundamentalClass_bijective ℂ (2*s) B o (2*s) 0 rfl).1.comp
      (Function.LeftInverse.injective (cohomologyModelInvFun_fun ℂ B (2*s))))
  · intro x
    rfl

end HodgeAtoms
