module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.cochain_total_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom_public.hodgeGroupComplexCirclePointHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.weight_bridge.canonical_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal.circle_action_eq_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped DirectSum Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Under the total Betti coefficient comparison and total cochain comparison, `b` carries each
transported canonical `(p, q)` piece onto the geometric `(p, q)` piece (zero outside the first
quadrant), so the comap splitting and `compC`-image splitting coincide; hence the weight action
of any parent Hodge structure with the geometric pieces coincides with the Hodge-group circle
action of the canonical transport. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.weight_bridge"]
theorem weight_bridge (Y : SmoothProjectiveComplexVariety) :
    let N := TopologicalSpace.dim Y.over.left
    let X := ComplexPoint Y.over
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.over.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.over.hom)
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y.over ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y.over (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1.trans eULC)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let comp : (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      (cochainTotalComparison TY).symm
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    (∀ p q : ℤ,
      (((canonicalRationalHodgeStructure Y.over).piece (p, q)).map compC.toLinearMap).map
          b.toLinearMap = hodge p q ∧
        (hodge p q).comap b.toLinearMap =
          ((canonicalRationalHodgeStructure Y.over).piece (p, q)).map compC.toLinearMap) ∧
    (∀ (D : RationalHodgeStructure H),
      (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) →
      ∀ (D' : RationalHodgeStructure H),
        D'.piece = (fun pq =>
          ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) →
        (∀ p q : ℤ, D.piece (p, q) = D'.piece (p, q)) ∧
        ∀ (z : Circle) (v : ℂ ⊗[ℚ] H),
          D.complexWeightAction z v =
            hodgeGroupComplexPointActionHom H D' (Offline.hodgeGroupComplexCirclePointHom H D' z) v) := by
  intro N X T HQ HC HQ_ulift HC_ulift H eULQ eULC b hodge TY comp compC
  have hpieces (p q : ℤ) :
      (((canonicalRationalHodgeStructure Y.over).piece (p, q)).map compC.toLinearMap).map
          b.toLinearMap = hodge p q := unliftedBettiCanonicalHodgePieces Y p q
  have hcomap (p q : ℤ) : (hodge p q).comap b.toLinearMap =
      ((canonicalRationalHodgeStructure Y.over).piece (p, q)).map compC.toLinearMap := by
    rw [← hpieces p q]
    exact Submodule.comap_map_eq_of_injective b.injective _
  refine ⟨fun p q => ⟨hpieces p q, hcomap p q⟩, ?_⟩
  intro D hD D' hD'
  have heq (pq : ℤ × ℤ) : D.piece pq = D'.piece pq := by
    obtain ⟨p, q⟩ := pq
    rw [hD p q, hD', hcomap p q]
  refine ⟨fun p q => heq (p, q), fun z v => ?_⟩
  rw [hodgeGroupCirclePointActionHom_eq_complexWeightAction]
  have hv : v ∈ ⨆ pq, D.piece pq := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem pq x hx =>
    rw [D.complexWeightAction_apply_of_mem z hx,
      D'.complexWeightAction_apply_of_mem z (heq pq ▸ hx)]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

end HodgeAtoms
