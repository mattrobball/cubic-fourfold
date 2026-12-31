module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.conjugate_whitney
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_euler
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- At any finite stage, a normal bundle identified conjugate-linearly with copies
of the weight-one line has signed complex Euler class equal to the corresponding
power of the negative projective parameter. -/
theorem signedEulerClass_stage_of_conjugate_whitney
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (N : borelApproximation Y s → Type) [TopologicalSpace (TotalSpace F N)]
    [∀ b, AddCommGroup (N b)] [∀ b, Module ℝ (N b)] [∀ b, Module ℂ (N b)]
    [∀ b, IsScalarTower ℝ ℂ (N b)] [∀ b, TopologicalSpace (N b)]
    [FiberBundle F N] [VectorBundle ℂ F N]
    {n : ℕ} (hF : Module.finrank ℂ F = n + 1) :
    let f := finiteModelProjectiveProjection Y s
    let E := (⇑f) *ᵖ (weightOneLineBundle s).Fiber
    let X := TopCat.of (borelApproximation Y s)
    let H (d : ℕ) := (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
    ∀ φ : ∀ b, N b ≃L⋆[ℂ] iteratedWhitney E n b,
      (Continuous fun v : TotalSpace F N =>
        TotalSpace.mk' (iteratedWhitneyFibre n) v.proj (φ v.proj v.snd)) →
      (DirectSum.of H (2 * n + 2) ((-1 : ℂ) ^ (n + 1) •
        singularCohomologyULiftEquiv ℂ X (2 * n + 2)
          ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 (2 * n + 2)
            (TauCeti.complexEulerClass F N hF))) :
        OrdinaryCohomologyRing (borelApproximation Y s) ℂ) =
        (-DirectSum.of H 2 ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) 2).hom
            (weightOneChernClass s))) ^ (n + 1) := by
  intro f E X H φ hφ
  let P := TauCeti.ComplexProjectiveSpace s
  let L := (weightOneLineBundle s).Fiber
  letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin s → ℂ) P
  letI := weightOneLineBundle_holomorphic s
  have hweight :
      singularCohomologyULiftEquiv ℂ (TopCat.of P) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of P)).1.2 2
          (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ))) =
        -weightOneChernClass s := by
    rw [weightOneChernClass_def s]
    simpa using congrArg Neg.neg (complexIntegralClass_integralFirstChernClass_eq s P L).symm
  have hline : TauCeti.lineFirstChernClass ℂ E (Module.finrank_self ℂ) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.ofHom f) 2).hom
          (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ)) := by
    rw [TauCeti.lineFirstChernClass_def, TauCeti.lineFirstChernClass_def]
    exact TauCeti.complexEulerClass_pullback ℂ L (r := 0) (Module.finrank_self ℂ) f
  have hcoeff := singularCohomologyMap_uliftEquiv_coefficientChange
    (X := X) (Y := TopCat.of P) (TopCat.ofHom f) 2
    (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ))
  refine (signedEulerClass_of_conjugate_whitney E N hF φ hφ).trans ?_
  rw [hline, ← hcoeff, hweight, map_neg, map_neg]

end HodgeAtoms
