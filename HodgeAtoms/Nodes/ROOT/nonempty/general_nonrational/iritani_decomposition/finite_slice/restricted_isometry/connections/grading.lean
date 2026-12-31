module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.intertwining

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Horizontal intertwining and the common Euler formula on columns imply grading intertwining on arbitrary sections. -/
theorem finiteSlice_of_horizontal_euler
    {A H V K L J Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : K → H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A) (E : Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (Z : H ⊗[ℂ] A → H ⊗[ℂ] A) (Y : V ⊗[ℂ] A → V ⊗[ℂ] A)
    (h : finiteSliceHorizontal b v ψ B C D E)
    (hz : finiteSliceEulerColumns b v ψ B C D E Z Y) :
  let S (s : K → A) := ∑ k, b k ⊗ₜ[ℂ] s k
  let F (s : K → A) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ψ i k
  ∀ s t, Z (S s) = S t → Y (F s) = F t := by
  obtain ⟨β, ξ, w, a, δ, T, U, hb, ht, hu, hT, hU, hX, hY⟩ :=
    (finiteSliceEulerColumns_iff b v ψ B C D E Z Y).mp hz
  obtain rfl := (funext hb).symm
  obtain ⟨hB, hD⟩ := (finiteSliceHorizontal_iff _ v ψ B C D E).mp h
  have hZ := finiteSlice_z_intertwining β v ψ B C (D ξ) (E ξ) w a δ T U hB (hD ξ) hT hU
    (fun k => (ht _).trans (hX k)) (fun k => (hu _).trans (hY k))
  intro S F s t hst
  exact (hu _).symm.trans (hZ s t ((ht _).trans hst))


end HodgeAtoms
