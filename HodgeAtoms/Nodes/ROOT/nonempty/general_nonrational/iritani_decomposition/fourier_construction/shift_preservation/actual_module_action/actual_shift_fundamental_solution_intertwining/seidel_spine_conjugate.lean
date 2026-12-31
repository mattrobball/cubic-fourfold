module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation
public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import Mathlib.Topology.FiberBundle.Constructions

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- The conjugation used for an inverse weight reverses the integral hyperplane class. -/
@[blueprint "HodgeAtoms.seidelSpineConjugate"]
theorem seidelSpineConjugate (k : ℕ) :
    TopCat.singularCohomologyMap
      (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2
      (Projectivization.hyperplaneClass (Fin (k + 2) → ℂ)) =
      -Projectivization.hyperplaneClass (Fin (k + 2) → ℂ) := by
  let PPt : TopCat.{0} := TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ))
  let etwist : PPt.singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ (ModuleCat.of ℤ (ULift ℤ)) 2 :=
    TauCeti.complexEulerClass (r := 0) ℂ (Projectivization.twistCore (n := k + 1) 1).Fiber
      (Module.finrank_self ℂ)
  have hconjEuler : (TopCat.singularCohomologyMap
        (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2).hom
        etwist =
      TauCeti.complexEulerClass (r := 0) ℂ
        (Projectivization.twistCore (n := k + 1) (-1)).Fiber (Module.finrank_self ℂ) := by
    obtain ⟨φ, hφcont⟩ := exceptionalFiberConjTwistEquiv k
    have h1 : TauCeti.complexEulerClass (r := 0) ℂ
          ((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
            (Projectivization.twistCore (n := k + 1) 1).Fiber)
          (Module.finrank_self ℂ) =
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2).hom
          etwist := by
      exact TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise
        (Module.finrank_self ℂ) (Module.finrank_self ℂ)
        (g := (exceptionalFiberProjectivizationConjugation k).toContinuousMap)
        (φ := fun x => ContinuousLinearEquiv.refl ℂ _)
        (Pullback.continuous_lift ℂ _ _)
    have h2 : TauCeti.complexEulerClass (r := 0) ℂ
          ((exceptionalFiberProjectivizationConjugation k).toContinuousMap *ᵖ
            (Projectivization.twistCore (n := k + 1) 1).Fiber)
          (Module.finrank_self ℂ) =
        TauCeti.complexEulerClass (r := 0) ℂ
          (Projectivization.twistCore (n := k + 1) (-1)).Fiber (Module.finrank_self ℂ) :=
      TauCeti.complexEulerClass_eq_of_fiberwise (Module.finrank_self ℂ)
        (Module.finrank_self ℂ) (φ := φ) hφcont
    rw [← h1]
    exact h2
  have h := TopCat.uliftIntegralCohomologyIso_naturality_apply
    (TopCat.ofHom (exceptionalFiberProjectivizationConjugation k).toContinuousMap) 2 etwist
  have he : (PPt.uliftIntegralCohomologyIso 2).hom etwist =
      Projectivization.hyperplaneClass (Fin (k + 2) → ℂ) :=
    Projectivization.complexEulerClass_twistCore_one (n := k + 1)
  rw [he] at h
  exact h.symm.trans ((congrArg (fun x => (PPt.uliftIntegralCohomologyIso 2).hom x)
    hconjEuler).trans (Projectivization.complexEulerClass_twistCore_neg_one (n := k + 1)))

end HodgeAtoms
