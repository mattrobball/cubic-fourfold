module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.oriented_real_vector_bundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic

public section

open Bundle

namespace HodgeAtoms

/-- Step 1 toward `complexLineBundleC1_eq_neg_tauCetiEuler`: the fibrewise real module structure
compatible with the complex one is the one obtained by restricting scalars from `ℂ`, and the
reindexed canonical complex orientation packages as an oriented real vector bundle whose fibre
orientations are read by complex frames as the standard orientation of `ℂ`. -/
@[blueprint "complex_line_bundle_oriented_real_bridge"]
theorem complexLineBundleOrientedRealBridge
    {M : Type} [TopologicalSpace M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [instR : ∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [∀ x, FiniteDimensional ℝ (L x)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L] :
    (∀ x, instR x = Module.complexToReal (L x)) ∧
    ∃ o : OrientedRealVectorBundle M ℂ L (Fin (Module.finrank ℝ ℂ)),
      (o.toVectorBundleOrientation =
        ((TauCeti.VectorBundleOrientation.complex ℂ L).reindex
          (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))).reindex
          (finCongr Complex.finrank_real_complex.symm)) ∧
      ∀ (x : M) (e : L x ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (Module.finrank ℝ ℂ)) (e.restrictScalars ℝ)
            (o.toVectorBundleOrientation x) =
          Complex.basisOneI.orientation.reindex ℝ ℂ
            (finCongr Complex.finrank_real_complex.symm) := by
  have h2 : 2 * Module.finrank ℂ ℂ = 2 := by simp
  have h3 : (2 : ℕ) = Module.finrank ℝ ℂ := Complex.finrank_real_complex.symm
  let o0 : TauCeti.VectorBundleOrientation ℂ L (Fin (Module.finrank ℝ ℂ)) :=
    ((TauCeti.VectorBundleOrientation.complex ℂ L).reindex (finCongr h2)).reindex (finCongr h3)
  refine ⟨fun x => ?_, ⟨⟨o0, ?_⟩, ?_, ?_⟩⟩
  · apply Module.ext'
    intro r v
    have h1 := smul_assoc r (1 : ℂ) v
    rw [one_smul] at h1
    have h2' : r • (1 : ℂ) = (r : ℂ) := by simp
    rw [h2'] at h1
    exact h1.symm
  · intro b
    rw [VectorBundle.finrank_eq ℝ ℂ L b, Fintype.card_fin]
  · rfl
  · intro x e
    have hlem := TauCeti.VectorBundleOrientation.map_orientation_eq_reindex_complex h2 e.symm
    have hsymm : e.symm.restrictScalars ℝ = (e.restrictScalars ℝ).symm := by
      ext v
      rfl
    calc Orientation.map (Fin (Module.finrank ℝ ℂ)) (e.restrictScalars ℝ) (o0 x)
        = (Orientation.map (Fin 2) (e.restrictScalars ℝ)
            (((TauCeti.VectorBundleOrientation.complex ℂ L).reindex (finCongr h2)) x)).reindex
            ℝ ℂ (finCongr h3) := by
          rw [TauCeti.VectorBundleOrientation.reindex_apply]
          exact Orientation.map_reindex _ _ _
      _ = Complex.orientation.reindex ℝ ℂ (finCongr h3) := by
          rw [← hlem, hsymm]
          congr 1
          exact Orientation.map_map_symm _ _
      _ = Complex.basisOneI.orientation.reindex ℝ ℂ
            (finCongr Complex.finrank_real_complex.symm) := rfl

end HodgeAtoms
