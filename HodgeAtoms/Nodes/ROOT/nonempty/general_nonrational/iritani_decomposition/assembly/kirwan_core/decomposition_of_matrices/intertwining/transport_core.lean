module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.intertwining.heq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.presented_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

attribute [local irreducible] blowupLaurent degreewiseBulkCoordinateCompletion laurentConeBulkGenerators

/-- Transporting an equality of complex algebras through an equality of algebra objects and a
heterogeneous equality of an intermediate point. -/
theorem eqToIso_toAlgEquiv_of_heq_chain
    {X A R : AlgCat.{0} ℂ} (hXA : X = A) (hAR : A = R)
    {x : ↥A} {x0 : ↥X} {y : ↥R}
    (hx0 : (eqToIso hXA).toAlgEquiv x0 = x) (hxx : HEq x0 y) :
    (eqToIso hAR).toAlgEquiv x = y :=
  (congrArg (fun w => (eqToIso hAR).toAlgEquiv w) hx0.symm).trans
    ((eqToIso_trans_toAlgEquiv hXA hAR x0).trans
      (eqToIso_toAlgEquiv_apply_of_heq_single (hXA.trans hAR) hxx))

/-- The coordinates of a cone-bulk completion package, read in an algebra equal to its completed
algebra, pass to the generators of any equal completion package. -/
theorem laurentConeBulkCoordinatesOn_generators_transport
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
    (h : A = coneBulkCompletedAlgebra q.2.2.2) :
    let Gq := laurentConeBulkGenerators (if Even r then -2 else -1) (blowupLaurent ℂ r)
      q.1 q.2.1 q.2.2.1 d q.2.2.2
    (eqToIso h).toAlgEquiv z = Gq.1 ∧
    (eqToIso h).toAlgEquiv a = Gq.2.1 ∧
    (∀ β : p.1, (eqToIso h).toAlgEquiv (Q β) =
      Gq.2.2.1 ⟨β.val, show β.val ∈ q.1 from (congrArg Sigma.fst hpq) ▸ β.2⟩) ∧
    ∀ k, (eqToIso h).toAlgEquiv (b k) = Gq.2.2.2 k := by
  obtain ⟨hcomp, _hτ, hz, ha, hQ, hb⟩ := hcoords
  obtain ⟨ltz, lta, ltQ, ltb⟩ := laurentConeBulkGenerators_transport (if Even r then -2 else -1) (blowupLaurent ℂ r) d hpq
  let Gp := laurentConeBulkGenerators (if Even r then -2 else -1) (blowupLaurent ℂ r) p.1 p.2.1 p.2.2.1 d p.2.2.2
  let Gq := laurentConeBulkGenerators (if Even r then -2 else -1) (blowupLaurent ℂ r) q.1 q.2.1 q.2.2.1 d q.2.2.2
  have hz' : (eqToIso h).toAlgEquiv z = Gq.1 :=
    eqToIso_toAlgEquiv_of_heq_chain hcomp h
      (eqToIso_toAlgEquiv_apply_of_heq_single hcomp hz.symm) ltz
  have ha' : (eqToIso h).toAlgEquiv a = Gq.2.1 :=
    eqToIso_toAlgEquiv_of_heq_chain hcomp h
      (eqToIso_toAlgEquiv_apply_of_heq_single hcomp ha.symm) lta
  have hQ' : ∀ β : p.1, (eqToIso h).toAlgEquiv (Q β) =
      Gq.2.2.1 ⟨β.val, show β.val ∈ q.1 from (congrArg Sigma.fst hpq) ▸ β.2⟩ := by
    intro β
    have hQβ : (eqToIso hcomp).toAlgEquiv (Gp.2.2.1 β) = Q β :=
      eqToIso_toAlgEquiv_apply_of_heq hcomp hQ.symm β
    let c : q.1 := ⟨β.val, (congrArg Sigma.fst hpq) ▸ β.2⟩
    have hβc : HEq β c := heq_subtype_of_val_eq (congrArg Sigma.fst hpq) rfl
    exact eqToIso_toAlgEquiv_of_heq_chain hcomp h hQβ (ltQ β c hβc)
  have hb' : ∀ k, (eqToIso h).toAlgEquiv (b k) = Gq.2.2.2 k := by
    intro k
    have hbk : (eqToIso hcomp).toAlgEquiv (Gp.2.2.2 k) = b k :=
      eqToIso_toAlgEquiv_apply_of_heq hcomp hb.symm k
    exact eqToIso_toAlgEquiv_of_heq_chain hcomp h hbk (ltb k)
  exact ⟨hz', ha', hQ', hb'⟩

end HodgeAtoms
