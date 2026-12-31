module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct DirectSum

namespace HodgeAtoms
open HodgeAtoms.Stack

/-- The ordered external cup product with a new first factor is the first factor cupped with
the pullback of the external cup product of the remaining factors. -/
theorem externalCupProduct_cons (K : Type) [CommRing K] {X Z W : TopCat.{0}}
    (p : W ⟶ Z) (n : ℕ) (f : Fin n → (Z ⟶ X)) (f' : Fin (n + 1) → (W ⟶ X))
    (hf : (fun i : Fin n => f' i.succ) = fun i => p ≫ f i)
    (a : OrdinaryCohomologyRing X K) (α : Fin n → OrdinaryCohomologyRing X K) :
    externalCupProduct K (n + 1) f' (Fin.cons a α) =
      ordinaryCohomologyPullback K (f' 0).hom a *
        ordinaryCohomologyPullback K p.hom (externalCupProduct K n f α) := by
  have hHead : externalCupProduct K (n + 1) f' (Fin.cases a α) =
      ordinaryCohomologyPullback K (f' 0).hom a *
        externalCupProduct K n (fun i => f' i.succ) α := by
    simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
      Fin.cases_zero, Fin.cases_succ]
    rfl
  show externalCupProduct K (n + 1) f' (Fin.cases a α) = _
  rw [hHead, hf, externalCupProduct_precomp]

/-- For a stable class of dimension `k`, the homology class used in the fixed-class
descendant correlator is the evaluation class of the psi-capped virtual class. The
statement uses the transport `hD` for the dimension, as in the definition of the
correlator, so the two sides have the expected homology type. -/
theorem evaluationCycleClass_descendantEvaluationCycle
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℕ)
    [AlgebraicGeometry.IsIntegral Y.over.left]
    [IsProjective Y.over.hom]
    [SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.over.hom]
    (hD : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ)
        + (tangentFirstChernClass Y.over
            (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β
        + (n : ℤ) - 3 - ∑ i, (b i : ℤ) = (k : ℤ))
    [AlgebraicGeometry.IsIntegral (schemePower Y.over n).left]
    [IsLocallyNoetherian (schemePower Y.over n).left]
    [IsProjective (schemePower Y.over n).hom]
    [LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ))] :
    HEq (projectiveCycleClass (schemePower Y.over n)
        (((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ)
          + (tangentFirstChernClass Y.over
              (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β
          + (n : ℤ) - 3 - ∑ i, (b i : ℤ))
        (descendantEvaluationCycle Y n β b))
      (evaluationCycleClass Y n β k (descendantPsiCapClass Y n β b (k : ℤ))) := by
  let _ : (schemePower Y.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower Y.over n).hom⟩
  rw [descendantEvaluationCycle_eq]
  dsimp only
  rw [hD]
  dsimp only
  unfold evaluationCycleClass
  dsimp only
  have hChow :
      (exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left (k : ℤ)).choose.toAddMonoidHom =
        chowGroupSchemeStackHom ℂ (schemePower Y.over n).left (k : ℤ) :=
    chowGroupSchemeStackHom_eq_of_compat ℂ (schemePower Y.over n).left (k : ℤ) _
      (exists_addEquiv_chowGroup_schemeStack ℂ (schemePower Y.over n).left (k : ℤ)).choose_spec
  rw [hChow]

end HodgeAtoms
