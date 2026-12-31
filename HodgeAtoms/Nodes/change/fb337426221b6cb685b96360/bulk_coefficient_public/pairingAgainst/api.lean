module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.pairingAgainst
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.Topology.Algebra.ProperAction.Basic
import all HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.pairingAgainst

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop



variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (d : {a : ℕ // 0 < a} → ℕ)





variable {V} {U : ℕ → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]



/-- Pairing against a class preserves the bulk filtrations. -/
theorem pairingAgainst_mem_filtration
    (B : (⨁ j, V j) →ₗ[ℂ] (⨁ j, V j) →ₗ[ℂ] (⨁ j, U j)) (e : ⨁ j, V j) (n : ℕ)
    (x : (⨁ j, V j) ⊗[ℂ] ConeBulkSuperPoly ℂ d) (hx : x ∈ coefficientFiltration V d n) :
    pairingAgainst d B e x ∈ coefficientFiltration U d n := by
  have hle : coefficientFiltration V d n ≤
      (coefficientFiltration U d n).comap (pairingAgainst d B e) :=
    Submodule.map₂_le.2 fun y _ s hs =>
      Submodule.apply_mem_map₂ (TensorProduct.mk ℂ (⨁ j, U j) (ConeBulkSuperPoly ℂ d))
        Submodule.mem_top hs
  exact hle hx

end HodgeAtoms.FormalLoop
