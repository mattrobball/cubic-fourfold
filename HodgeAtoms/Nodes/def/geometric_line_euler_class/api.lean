module

public import HodgeAtoms.Nodes.«def».geometric_line_euler_class
import all HodgeAtoms.Nodes.«def».geometric_line_euler_class
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

namespace HodgeAtoms

/-- Conversion from the raw integral class to the geometric Euler class. -/
theorem geometricLineEulerClass_def
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (hRank : Module.finrank ℂ F = 1) :
    geometricLineEulerClass T F E hRank = -integralLineFirstChernClass T F E hRank := by
  rfl

/-- Conversion for a line with model fibre ℂ, written directly in terms of the
Euler class of the reindexed Tau Ceti orientation in lifted integral coefficients. -/
theorem geometricLineEulerClass_eq_neg_tauCetiEuler
    (M : Type) [TopologicalSpace M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L] :
    let X := TopCat.of M
    let o : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    geometricLineEulerClass M ℂ L (Module.finrank_self ℂ) =
      -((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ X).1).hom
          (o.eulerClass Complex.finrank_real_complex) := by
  refine (geometricLineEulerClass_def M ℂ L (Module.finrank_self ℂ)).trans (congrArg Neg.neg ?_)
  refine (integralLineFirstChernClass_eq M ℂ L (Module.finrank_self ℂ)).trans ?_
  refine (singularCohomologyULiftEquiv_apply ℤ (TopCat.of M) 2
    (TauCeti.lineFirstChernClass ℂ L (Module.finrank_self ℂ))).trans ?_
  exact congrArg
    (fun u => ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℤ (TopCat.of M)).1).hom u)
    ((TauCeti.lineFirstChernClass_def ℂ L (Module.finrank_self ℂ)).trans
      (TauCeti.complexEulerClass_def ℂ L (r := 0) (Module.finrank_self ℂ)))

end HodgeAtoms
