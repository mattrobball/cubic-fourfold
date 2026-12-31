module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import TauCeti.Geometry.Toric.Algebraic.Regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.fan_of_cone_fans
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

public section

open TauCeti.Toric

namespace HodgeAtoms

universe u

/-- Fans given on every cone of every fan of a subdivision `Δ` of a cone complex, compatible with
faces of cones and with faces of cells, glue to a subdivision refining `Δ` cell by cell. -/
@[blueprint "exists_subdivision_of_cone_fans"]
theorem ConeComplex.Subdivision.exists_of_cone_fans {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (Ψ : ∀ c : K.Cell, (Δ.fan c).cones → Fan (K.cellLattice c))
    (hsupp : ∀ c (σ : (Δ.fan c).cones), (Ψ c σ).support = (σ.1 : Set (K.rays c → ℝ)))
    (hcompat : ∀ c (σ τ : (Δ.fan c).cones), τ.1.IsFaceOf σ.1 →
      (Ψ c τ).cones = {κ | κ ∈ (Ψ c σ).cones ∧ κ ≤ τ.1})
    (hcell : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ (σ : (Δ.fan c).cones) (σ' : (Δ.fan d).cones),
        (∀ v ∈ σ.1, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        σ'.1 = σ.1.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) →
        (Ψ d σ').cones =
          (fun κ => κ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) '' (Ψ c σ).cones) :
    ∃ D : K.Subdivision, (∀ c, (D.fan c).IsSubdivision (Δ.fan c)) ∧
      (∀ c (σ : (Δ.fan c).cones), {κ | κ ∈ (D.fan c).cones ∧ κ ≤ σ.1} = (Ψ c σ).cones) ∧
      ((∀ c σ, (Ψ c σ).IsRegular) → ∀ c, (D.fan c).IsRegular) := by
  classical
  have : Finite K.Ray := K.isRegular.finite_ray
  choose F hsub hres hreg using fun c =>
    exists_fan_of_cone_fans (Δ.fan c) (Ψ c) (hsupp c) (hcompat c)
  have hmem : ∀ c (σ : (Δ.fan c).cones) κ, κ ∈ (F c).cones → κ ≤ σ.1 → κ ∈ (Ψ c σ).cones := by
    intro c σ κ h h'
    rw [← hres c σ]
    exact ⟨h, h'⟩
  have hmem' : ∀ c (σ : (Δ.fan c).cones) κ, κ ∈ (Ψ c σ).cones → κ ∈ (F c).cones ∧ κ ≤ σ.1 := by
    intro c σ κ h
    rw [← hres c σ] at h
    exact h
  refine ⟨⟨F, fun c => (hsub c).support_eq.trans (Δ.support_eq c), ?_⟩, hsub, hres,
    fun h c => hreg c (h c)⟩
  intro c d h hdc
  apply Set.Subset.antisymm
  · intro κ' hκ'
    obtain ⟨σ', hσ', hle⟩ := (hsub d).exists_cone_le hκ'
    rw [Δ.face_compat c d h hdc] at hσ'
    obtain ⟨σ, ⟨hσ, hface⟩, rfl⟩ := hσ'
    have hσ'd : σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈ (Δ.fan d).cones := by
      rw [Δ.face_compat c d h hdc]
      exact ⟨σ, ⟨hσ, hface⟩, rfl⟩
    have h1 := hmem d ⟨_, hσ'd⟩ κ' hκ' hle
    rw [hcell c d h hdc ⟨σ, hσ⟩ ⟨_, hσ'd⟩ hface rfl] at h1
    obtain ⟨κ, hκ, rfl⟩ := h1
    obtain ⟨hκF, hκσ⟩ := hmem' c ⟨σ, hσ⟩ κ hκ
    exact ⟨κ, ⟨hκF, fun v hv => hface v (hκσ hv)⟩, rfl⟩
  · rintro _ ⟨κ, ⟨hκ, hface⟩, rfl⟩
    obtain ⟨σ₀, hσ₀, hle⟩ := (hsub c).exists_cone_le hκ
    let _ : Fintype (K.rays c) := Fintype.ofFinite _
    let φ : Module.Dual ℝ (K.rays c → ℝ) :=
      ∑ r : K.rays c with r.1 ∉ K.rays d, LinearMap.proj r
    have hφ : ∀ v : K.rays c → ℝ, φ v = ∑ r : K.rays c with r.1 ∉ K.rays d, v r := by
      intro v
      simp [φ]
    have hpos : ∀ v ∈ σ₀, ∀ r, 0 ≤ v r := by
      intro v hv r
      have h1 : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨σ₀, hσ₀, hv⟩
      rw [Δ.support_eq c] at h1
      exact ((PointedCone.mem_positive ℝ _).1 h1) r
    let σ := σ₀ ⊓ PointedCone.ofSubmodule (LinearMap.ker φ)
    have hσface : σ.IsFaceOf σ₀ := PointedCone.isFaceOf_inf_ker fun v hv => by
      rw [hφ]
      exact Finset.sum_nonneg fun r _ => hpos v hv r
    have hσ : σ ∈ (Δ.fan c).cones := (Δ.fan c).mem_of_isFaceOf hσ₀ hσface
    have hσzero : ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0 := by
      intro v hv r hr
      have h0 : φ v = 0 := hv.2
      rw [hφ] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hpos v hv.1 s).1 h0 r
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
    have hκσ : κ ≤ σ := fun v hv => by
      refine ⟨hle hv, ?_⟩
      show φ v = 0
      rw [hφ]
      exact Finset.sum_eq_zero fun r hr => hface v hv r (Finset.mem_filter.1 hr).2
    have hσ'd : σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈ (Δ.fan d).cones := by
      rw [Δ.face_compat c d h hdc]
      exact ⟨σ, ⟨hσ, hσzero⟩, rfl⟩
    have h1 : κ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) ∈ (Ψ d ⟨_, hσ'd⟩).cones := by
      rw [hcell c d h hdc ⟨σ, hσ⟩ ⟨_, hσ'd⟩ hσzero rfl]
      exact ⟨κ, hmem c ⟨σ, hσ⟩ κ hκ hκσ, rfl⟩
    exact (hmem' d _ _ h1).1

end HodgeAtoms
