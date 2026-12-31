module

public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild2
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.Concepts.line_euler_coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.integralLineFirstChernClass_spanModel_eq_eulerClass_choose»

/-!
# The equivariant first Chern class and the integral first Chern class of the second stage
-/

public section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- The complex image of the integral first Chern class of a line bundle core is the Euler class of
its chosen complex orientation class. -/
private theorem uliftEquiv_lineFirstChernClass_eq_eulerClass_choose {B ι : Type}
    [TopologicalSpace B] (Z : VectorBundleCore ℂ B ℂ ι) :
    singularCohomologyULiftEquiv ℂ (TopCat.of B) 2
        ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 2
          (TauCeti.lineFirstChernClass ℂ Z.Fiber (Module.finrank_self ℂ))) =
      (Complex.finrank_real_complex ▸
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber
          (Module.finrank ℝ ℂ)).hom
          (Classical.choose (complexCoeffOrientationThomClass_exists_unique Z).exists) :
        (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
  (complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass Z.Fiber).symm.trans
    (eulerClass_choose_pointIndexedCore_eq_public Z)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
  [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
  (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
  (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
    (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
  (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
    (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))

/-- The equivariant first Chern class is the negative of the complex image of the integral first
Chern class of the associated line bundle on the second Borel stage. -/
theorem equivariantFirstChernClass_eq_neg_lineFirstChernClass :
    equivariantFirstChernClass Y L ρ h₁ hₘ hc =
      -singularCohomologyULiftEquiv ℂ (TopCat.of (borelApproximation Y 2)) 2
        ((singularCoefficientChange (Int.castRingHom ℂ)
            (TopCat.of (borelApproximation Y 2))).1.2 2
          (TauCeti.lineFirstChernClass ℂ (borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2).Fiber
            (Module.finrank_self ℂ))) := by
  have h := uliftEquiv_lineFirstChernClass_eq_eulerClass_choose
    (borelAssociatedLineBundle Y L ρ h₁ hₘ hc 2)
  rw [equivariantFirstChernClass_eq_neg_eulerClass_choose]
  refine congrArg Neg.neg (Eq.trans ?_ h.symm)
  apply eq_of_heq
  refine HEq.trans ?_ (HEq.symm (eqRec_heq_self _ _))
  apply HEq.trans
  · exact eqRec_heq_self _ _
  · exact eqRec_heq_self _ _

end HodgeAtoms
