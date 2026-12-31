module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- Finite model inclusions commute with the stage maps induced by an equivariant map. -/
theorem finiteModelInclusion_borelApproximationMap_comm
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    {s t : ℕ} (hst : s ≤ t) (x : borelApproximation F s) :
    finiteModelInclusion F' s t hst (borelApproximationMap f hf s x) =
      borelApproximationMap f hf t (finiteModelInclusion F s t hst x) := by
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
  rw [borelApproximationMap_mk, finiteModelInclusion_mk, finiteModelInclusion_mk,
    borelApproximationMap_mk]

/-- Exactness of ranges: the range of a stage map is the preimage of the range of the
later stage map under the finite model inclusion. -/
theorem range_borelApproximationMap_eq_preimage_finiteModelInclusion
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    {s t : ℕ} (hst : s ≤ t) :
    Set.range (borelApproximationMap f hf s) =
      (finiteModelInclusion F' s t hst) ⁻¹' Set.range (borelApproximationMap f hf t) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨finiteModelInclusion F s t hst z,
      (finiteModelInclusion_borelApproximationMap_comm f hf hst z).symm⟩
  · intro hx
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨z, hz⟩ := hx
    obtain ⟨⟨w, y'⟩, rfl⟩ := Quotient.exists_rep z
    rw [borelApproximationMap_mk, finiteModelInclusion_mk] at hz
    obtain ⟨t0, ht1, ht2⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hz
    refine ⟨TauCeti.BalancedProduct.mk ℂˣ (t0 • v) y', ?_⟩
    rw [borelApproximationMap_mk, ← ht2, TauCeti.BalancedProduct.mk_smul_left, ← mul_smul,
      inv_mul_cancel, one_smul]

end HodgeAtoms
