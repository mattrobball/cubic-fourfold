module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.signed_coefficient
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- The Gysin orientation sign cancels the sign of a conjugate-linear identification
with a sum of copies of a line. -/
theorem signedEulerClass_of_conjugate_whitney
    {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (N : B → Type) [TopologicalSpace (TotalSpace F N)] [∀ b, AddCommGroup (N b)]
    [∀ b, Module ℝ (N b)] [∀ b, Module ℂ (N b)] [∀ b, IsScalarTower ℝ ℂ (N b)]
    [∀ b, TopologicalSpace (N b)] [FiberBundle F N] [VectorBundle ℂ F N]
    {n : ℕ} (hF : Module.finrank ℂ F = n + 1)
    (φ : ∀ b, N b ≃L⋆[ℂ] iteratedWhitney E n b)
    (hφ : Continuous fun v : TotalSpace F N =>
      TotalSpace.mk' (iteratedWhitneyFibre n) v.proj (φ v.proj v.snd)) :
    let X := TopCat.of B
    let H (d : ℕ) := (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
    (DirectSum.of H (2 * n + 2) ((-1 : ℂ) ^ (n + 1) •
      singularCohomologyULiftEquiv ℂ X (2 * n + 2)
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 (2 * n + 2)
          (TauCeti.complexEulerClass F N hF))) : OrdinaryCohomologyRing B ℂ) =
      (DirectSum.of H 2 (singularCohomologyULiftEquiv ℂ X 2
        ((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 2
          (TauCeti.lineFirstChernClass ℂ E (Module.finrank_self ℂ))))) ^ (n + 1) := by
  intro X H
  have he := TauCeti.complexEulerClass_eq_neg_one_pow_smul_of_conjugateFiberwise
    (E := iteratedWhitney E n) (E' := N) (φ := φ) (finrank_iteratedWhitneyFibre n) hF hφ
  rw [complexEulerClass_iteratedWhitney] at he
  rw [he]
  have hh := signed_coefficient_image X (2 * n + 2) (n + 1) (eulerClassPower E n)
  have hl := signed_coefficient_image X 2 0
    (TauCeti.lineFirstChernClass ℂ E (Module.finrank_self ℂ))
  rw [pow_zero, one_smul, pow_zero, one_smul] at hl
  exact (congrArg (DirectSum.of H _) hh).trans ((eulerClassPower_complex_image E n).trans
    (congrArg (fun x : H 2 => (DirectSum.of H 2 x : OrdinaryCohomologyRing B ℂ) ^ (n + 1))
      hl.symm))

end HodgeAtoms
