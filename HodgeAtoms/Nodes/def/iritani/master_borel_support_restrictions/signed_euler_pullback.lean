module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.stage_signed_euler
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.negative_parameter_power
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.chern_coefficients

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- A pulled-back signed Euler class determines a Borel class at its defining stage.
Only the bundle after pullback needs to be identified with the conjugate sum. -/
theorem borel_signedEulerClass_pullback
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {B : Type} [TopologicalSpace B]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (N : B → Type) [TopologicalSpace (TotalSpace F N)]
    [∀ b, AddCommGroup (N b)] [∀ b, Module ℝ (N b)] [∀ b, Module ℂ (N b)]
    [∀ b, IsScalarTower ℝ ℂ (N b)] [∀ b, TopologicalSpace (N b)]
    [FiberBundle F N] [VectorBundle ℂ F N]
    {n : ℕ} (hF : Module.finrank ℂ F = n + 1)
    (g : C(borelApproximation Y (2 * n + 2), B)) :
    let s := 2 * n + 2
    let f := finiteModelProjectiveProjection Y s
    let E := (⇑f) *ᵖ (weightOneLineBundle s).Fiber
    let M := (⇑g) *ᵖ N
    ∀ φ : ∀ b, M b ≃L⋆[ℂ] iteratedWhitney E n b,
      (Continuous fun v : TotalSpace F M =>
        TotalSpace.mk' (iteratedWhitneyFibre n) v.proj (φ v.proj v.snd)) →
      DirectSum.of (borelRingFamily Y) s
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom g) s).hom ((-1 : ℂ) ^ (n + 1) •
            singularCohomologyULiftEquiv ℂ (TopCat.of B) s
              ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 s
                (TauCeti.complexEulerClass F N hF)))) = (-borelLambda Y ℂ) ^ (n + 1) := by
  intro s f E M φ hφ
  refine borel_neg_lambda_pow_of_stage Y n _ ?_
  refine Eq.trans ?_ (signedEulerClass_stage_of_conjugate_whitney Y s M hF φ hφ)
  apply congrArg (DirectSum.of (borelStageFamily Y s) s)
  rw [map_smul]
  apply congrArg (fun x : borelStageFamily Y s s => (-1 : ℂ) ^ (n + 1) • x)
  refine (singularCohomologyMap_uliftEquiv_coefficientChange
    (TopCat.ofHom g) s (TauCeti.complexEulerClass F N hF)).trans ?_
  exact congrArg (fun x => singularCohomologyULiftEquiv ℂ (borelApproximation Y s) s
    ((singularCoefficientChange (Int.castRingHom ℂ) (borelApproximation Y s)).1.2 s x))
      (TauCeti.complexEulerClass_pullback F N hF g).symm

end HodgeAtoms
