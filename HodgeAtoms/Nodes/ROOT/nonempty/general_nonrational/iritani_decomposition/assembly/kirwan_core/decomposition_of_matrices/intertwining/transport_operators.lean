module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.intertwining.heq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.intertwining.transport_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.laurent_cone_bulk_conj
import Mathlib.Topology.Order

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

attribute [local irreducible] blowupLaurent degreewiseBulkCoordinateCompletion laurentConeBulkGenerators

/-- Conjugate the Laurent operators to an equal completion, keeping the curve
characters as restrictions of the same character of the ambient lattice. -/
theorem kirwan_transport_operators
    {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    {d : {k : ℕ // 0 < k} → ℕ}
    {p q : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      ConeBulkCompletionData ℂ (blowupLaurent ℂ r).1 (blowupLaurent ℂ r).2.2.2.1
        QW degQ eQ d}
    (hpq : p = q)
    {A : AlgCat.{0} ℂ} {τ : TopologicalSpace A}
    {z a : ↥A} {Q : ↥p.1 → ↥A} {b : {k : ℕ // 0 < k} → ↥A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even r then -2 else -1) (blowupLaurent ℂ r)
      p.1 p.2.1 p.2.2.1 d p.2.2.2 A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ p.1 _ d z a Q b)
    (h : A = coneBulkCompletedAlgebra q.2.2.2) :
    let Gq := laurentConeBulkGenerators (if Even r then -2 else -1) (blowupLaurent ℂ r)
      q.1 q.2.1 q.2.2.1 d q.2.2.2
    let e := (eqToIso h).toAlgEquiv
    letI : TopologicalSpace A := τ
    letI : TopologicalSpace (coneBulkCompletedAlgebra q.2.2.2) := TopologicalSpace.coinduced e τ
    ∃ ops' : LaurentConeBulkOperators (coneBulkCompletedAlgebra q.2.2.2) q.1 d
        Gq.1 Gq.2.1 Gq.2.2.1 Gq.2.2.2,
      Continuous e ∧ e z = Gq.1 ∧ e a = Gq.2.1 ∧
      (∀ (c : p.1) (c' : q.1), c.val = c'.val → e (Q c) = Gq.2.2.1 c') ∧
      (∀ k, e (b k) = Gq.2.2.2 k) ∧
      (∀ k x, e (ops.bulkDerivative k x) = ops'.bulkDerivative k (e x)) ∧
      (∀ (χ : Λ →+ ℂ) w x, e (ops.curveDerivation (χ.comp p.1.subtype) w x) =
        ops'.curveDerivation (χ.comp q.1.subtype) w (e x)) ∧
      (∀ x, e (ops.parity x) = ops'.parity (e x)) ∧
      (∀ x, e (ops.reflect x) = ops'.reflect (e x)) ∧
      ∀ x, e (ops.zEuler x) = ops'.zEuler (e x) := by
  subst q
  intro G e
  let _ : TopologicalSpace A := τ
  let _ : TopologicalSpace (coneBulkCompletedAlgebra p.2.2.2) := TopologicalSpace.coinduced e τ
  obtain ⟨hz, ha, hQ, hb⟩ :=
    laurentConeBulkCoordinatesOn_generators_transport r (p := p) rfl hcoords h
  have hQ' : ∀ c, e (Q c) = G.2.2.1 c := fun c => hQ c
  obtain ⟨ops', hD, hC, hP, hR, hZ⟩ :=
    laurentConeBulkOperators_conj (U := ↥(coneBulkCompletedAlgebra p.2.2.2))
      (Q' := G.2.2.1) (b' := G.2.2.2) ops h rfl hz ha hQ' hb
  refine ⟨ops', continuous_coinduced_rng, hz, ha, ?_, hb, hD,
    fun χ => hC (χ.comp p.1.subtype), hP, hR, hZ⟩
  intro c c' hc
  exact (hQ' c).trans (congrArg G.2.2.1 (Subtype.ext hc))

end HodgeAtoms
