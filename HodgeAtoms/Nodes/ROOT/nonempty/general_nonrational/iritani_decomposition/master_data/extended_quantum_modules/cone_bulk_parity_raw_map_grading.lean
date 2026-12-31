module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.Topology.Instances.RealVectorSpace
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.FiniteType

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

theorem coneBulkParityRawMap_preservesGrading
    (R : Type) [CommRing R] (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d)
    (w : ℤ) (x : ConeBulkRawCoefficientAlgebra R d M)
    (hx : x ∈ data.grading w) : coneBulkParityRawMap R d M x ∈ data.grading w := by
  let GB : TauCeti.InternalGrading R (NatBulkSuperPolynomialAlgebra R d) ℤ :=
    ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
      (superPolyBulkFiltration R d).2.1⟩
  let SM := TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let fP := coneBulkParityRawMap R d M
  obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
  rw [hgrad_eq] at hx ⊢
  let GS_ig : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hS_int⟩
  let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
  refine GSM.tensorProduct_piece_le_of_add_eq GB
    (C := ((GSM.tensorProduct GB).piece w).comap fP)
    (fun u₁ u₂ hu sm hsm b hb => ?_) hx
  change fP (sm ⊗ₜ[R] b) ∈ (GSM.tensorProduct GB).piece w
  rw [show fP = _ from coneBulkParityRawMap_eq_lTensor R d M, LinearMap.lTensor_tmul]
  rw [← hu]
  have hpiece := natConeBulkSuperGrading_piece R d u₂
  have hb' : b ∈ (natConeBulkSuperGrading R d).piece u₂ :=
    (congrArg (fun U => b ∈ U) hpiece).mpr hb
  have hpres := natConeBulkSuperParityMap_preservesGrading R d u₂ b hb'
  have hpres' : natBulkSuperParityMap R d b ∈ GB.piece u₂ :=
    (congrArg (fun U => natBulkSuperParityMap R (J := PNat) d b ∈ U) hpiece).mp hpres
  exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm hpres'

end HodgeAtoms
