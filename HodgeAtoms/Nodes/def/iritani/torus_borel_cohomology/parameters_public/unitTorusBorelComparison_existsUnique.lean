module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique.exists
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique.bijective

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms



/-- The comparison of rank-one Borel cohomology with the Borel cohomology of the one-coordinate
torus: there is a unique algebra isomorphism which, in each degree and on each later finite model,
is the pullback of the stable class. -/
@[blueprint "unit_torus_borel_comparison_exists_unique"]
theorem unitTorusBorelComparison_existsUnique (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] :
    letI := unitTorusAction Z
    ∃! F : BorelCohomologyRing Z ℂ ≃ₐ[ℂ] torusBorelCohomology Unit Z,
      ∀ (k : ℕ) (x : borelCohomology (ModuleCat.of ℂ ℂ) Z k) (n : ℕ) (h : k ≤ n),
        (F (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) k x)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z n).hom
            (DirectSum.of (fun k => ((borelApproximation Z n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) k
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k n h).symm x)) := by
  letI := unitTorusAction Z
  obtain ⟨f, hf⟩ := unitTorusBorelComparison_exists Z
  have hbij := unitTorusBorelComparison_bijective Z f hf
  refine ⟨AlgEquiv.ofBijective f hbij, hf, fun G hG => ?_⟩
  ext y : 1
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of k x =>
    apply Subtype.ext
    funext n
    by_cases h : k ≤ n
    · exact (hG k x n h).trans (hf k x n h).symm
    · have hnk : n ≤ k := (not_le.mp h).le
      rw [← torusBorelCohomology_pullback_inclusion (G _) hnk,
        ← torusBorelCohomology_pullback_inclusion (AlgEquiv.ofBijective f hbij _) hnk]
      congr 2
      exact (hG k x k le_rfl).trans (hf k x k le_rfl).symm
  | add a b ha hb => rw [map_add, map_add, ha, hb]

section



end





end HodgeAtoms
