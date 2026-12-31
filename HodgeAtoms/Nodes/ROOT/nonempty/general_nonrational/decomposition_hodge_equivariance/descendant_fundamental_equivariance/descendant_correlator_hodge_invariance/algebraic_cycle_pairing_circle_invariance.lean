module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.algebraic_cycle_pairing_hodge_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.algebraic_cycle_pairing_multilinear_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.algebraic_cycle_pairing_weight_invariance
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Topology.Algebra.Module.ModuleTopology

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Evaluation of the ordered external cup product on a rational algebraic cycle in the
product `P = Y^m` gives a form linear in the cycle and multilinear in the insertions.
The scalar extension is invariant under the complexified Hodge circle action. The product is
specified by its projections and limiting property, and the circle weights are specified by
`canonicalRationalHodgeStructure` transported along `cochainModelComparison`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.algebraic_cycle_pairing_circle_invariance"]
theorem algebraicCyclePairingCircleInvariance
    (Y P : SmoothProjectiveComplexVariety) (N m : ℕ)
    [SmoothOfRelativeDimension N Y.over.hom] (hm : 0 < m)
    (pr : Fin m → (P.over ⟶ Y.over))
    (_hProduct : Nonempty (Limits.IsLimit
      (Limits.Fan.mk (f := fun _ : Fin m => Y.over) P.over pr)))
    (k : ℤ) :
    letI : IsLocallyNoetherian P.over.left := inferInstanceAs (IsLocallyNoetherian P.scheme)
    letI : LocallyOfFiniteType (P.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType P.structureMap)
    let TY := TopCat.of (ComplexPoint Y.over)
    let TP := TopCat.of (ComplexPoint P.over)
    let B (T : TopCat.{0}) (d : ℕ) : Type :=
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
    let H := DirectSum ℕ (B TY)
    let comp :
        (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    letI : FiniteDimensional ℚ H :=
      letI := ((geometricHodgeFacts).1 Y.over).1
      comp.finiteDimensional
    let A := ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k
    let evaluate (k : ℤ) :
        (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup P.over.left k) →
        DirectSum ℕ (B TP) → ℚ :=
      match k with
      | .negSucc _ => fun _ _ => 0
      | .ofNat d => fun a v =>
        if d ≤ m * N then
          (TP.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * d)
            (DirectSum.component ℚ ℕ (B TP) (2 * d) v)).hom
              (projectiveCycleClass P.over (Int.ofNat d) a)
        else 0
    ∃ D : RationalHodgeStructure H,
      D.piece = (fun pq =>
        ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) ∧
    ∃ Φ : A →ₗ[ℚ] MultilinearMap (RingHom.id ℚ) (fun _ : Fin m => H) ℚ,
      (∀ (a : A) (α : Fin m → H), Φ a α =
        evaluate k a (externalCupProduct ℚ m (fun i => complexAnalytification.map (pr i)) α)) ∧
      (∀ (a : A) (z : Circle) (α : Fin m → ℂ ⊗[ℚ] H),
        let ΦC := formStabilizerScalarExtension (Φ a) ℂ
        ΦC (fun i => D.complexWeightAction z (α i)) = ΦC α) := by
  obtain ⟨D, hD⟩ := algebraicCyclePairingHodgeTransport Y
  obtain ⟨Φ, hΦ⟩ := algebraicCyclePairingMultilinearForm Y P N m hm pr _hProduct k
  exact ⟨D, hD, Φ, hΦ, algebraicCyclePairingWeightInvariance Y P N m hm pr _hProduct k D Φ hD hΦ⟩

end HodgeAtoms
