module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_trace
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_cap_transfer
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.borel_stage_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph

public section
open CategoryTheory AlgebraicTopology.Singular MonoidalCategory
open scoped Classical
namespace HodgeAtoms

local notation "Hβ(" X ")" => (fun j => (TopCat.singularCohomology
  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Moving an integral degree-two factor from an arbitrary total insertion
onto a rational homology class leaves the mixed pairing unchanged. -/
theorem bigJFixed_pairing_step (X : TopCat.{0}) (m : ℕ) (c : Cohomology ℤ X 2)
    (z : Homology ℚ X (2*(m+1))) (w : OrdinaryCohomologyRing X ℂ) :
    mixedKroneckerPairing ℂ X (2*(m+1))
      ((DirectSum.of Hβ(X) 2 (complexIntegralClass X 2 c) * w) (2*(m+1))) z =
      mixedKroneckerPairing ℂ X (2*m) (w (2*m)) (rationalCapTwo X m c z) := by
  obtain ⟨hT, hK, hC, o, -⟩ := exists_borelStageComplexOrientation 0
  obtain ⟨tr, -, ht⟩ := bigJFixed_stage_trace 0 o
  let B := borelApproximation PUnit.{1} 0
  let e : B ≃ₜ TauCeti.ComplexProjectiveSpace 0 :=
    IsHomeomorph.homeomorph _ (finiteModelProjectiveProjection_point_isHomeomorph 0)
  let p : X ⟶ B := TopCat.ofHom (ContinuousMap.const X (e.symm (Classical.arbitrary _)))
  rw [← ht X p _ z, ← ht X p _ (rationalCapTwo X m c z)]
  have he := virtualBorelPushforward_cap_ambient_degree_two (B := ↥B)
    (2*0) o p (v := 2*m) (n := 2*(m+1)) (by omega)
    (qToCHomology X _ z) (complexIntegralClass X 2 c) w
  rw [qToCHomology_rationalCapTwo, he]

end HodgeAtoms
