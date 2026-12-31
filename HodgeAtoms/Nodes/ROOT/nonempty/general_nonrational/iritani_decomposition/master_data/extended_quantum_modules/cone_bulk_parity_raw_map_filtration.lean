module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.Topology.Instances.RealVectorSpace
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.Basic

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

theorem coneBulkParityRawMap_preservesFiltration
    (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d)
    (n : ℕ) (x : ConeBulkRawCoefficientAlgebra R d M)
    (hx : x ∈ data.J n) : coneBulkParityRawMap R d M x ∈ data.J n := by
  let J := data.J
  let hJ_eq := data.J_eq
  let paritySuper := natBulkSuperParityMap R d
  let fP := coneBulkParityRawMap R d M
  change x ∈ (J n).restrictScalars R at hx
  change fP x ∈ (J n).restrictScalars R
  rw [hJ_eq n] at hx ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, m, b, rfl, hmb⟩
    rw [show fP = _ from coneBulkParityRawMap_eq_lTensor R d M, LinearMap.lTensor_tmul]
    exact Submodule.subset_span ⟨s, m, paritySuper b, rfl,
      hmb.elim Or.inl (fun hb => Or.inr
        (natConeBulkSuperParityMap_preservesFiltration R d n b hb))⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

end HodgeAtoms
