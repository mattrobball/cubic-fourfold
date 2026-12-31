module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Convex.Cone.Face.Basic

public section

open TauCeti.Toric

namespace HodgeAtoms

/-- Fans given on every cone of a fan `Φ`, compatible with passing to faces, glue to a subdivision
of `Φ` which induces the given fan on each cone. It is regular when the given fans are. -/
@[blueprint "exists_fan_of_cone_fans"]
theorem exists_fan_of_cone_fans {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Φ : Fan i) (Ψ : Φ.cones → Fan i)
    (hsupp : ∀ σ : Φ.cones, (Ψ σ).support = (σ.1 : Set V))
    (hcompat : ∀ σ τ : Φ.cones, τ.1.IsFaceOf σ.1 →
      (Ψ τ).cones = {κ | κ ∈ (Ψ σ).cones ∧ κ ≤ τ.1}) :
    ∃ F : Fan i, F.IsSubdivision Φ ∧
      (∀ σ : Φ.cones, {κ | κ ∈ F.cones ∧ κ ≤ σ.1} = (Ψ σ).cones) ∧
      ((∀ σ, (Ψ σ).IsRegular) → F.IsRegular) := by
  have hle : ∀ (σ : Φ.cones), ∀ κ ∈ (Ψ σ).cones, κ ≤ σ.1 := by
    intro σ κ hκ x hx
    have h : x ∈ (Ψ σ).support := (Ψ σ).mem_support.2 ⟨κ, hκ, hx⟩
    rwa [hsupp σ] at h
  let F : Fan i :=
    { lattice := Φ.lattice
      cones := ⋃ σ : Φ.cones, (Ψ σ).cones
      finite_cones := by
        have : Finite Φ.cones := Φ.finite_cones.to_subtype
        exact Set.finite_iUnion fun σ => (Ψ σ).finite_cones
      isToricCone := fun κ hκ => by
        obtain ⟨σ, h⟩ := Set.mem_iUnion.1 hκ
        exact (Ψ σ).isToricCone h
      mem_of_isFaceOf := fun κ ρ hκ hρ => by
        obtain ⟨σ, h⟩ := Set.mem_iUnion.1 hκ
        exact Set.mem_iUnion.2 ⟨σ, (Ψ σ).mem_of_isFaceOf h hρ⟩
      inf_isFaceOf_left := fun κ₁ κ₂ h₁ h₂ => by
        obtain ⟨σ₁, h₁⟩ := Set.mem_iUnion.1 h₁
        obtain ⟨σ₂, h₂⟩ := Set.mem_iUnion.1 h₂
        let τ : Φ.cones := ⟨σ₁.1 ⊓ σ₂.1, Φ.inf_mem σ₁.2 σ₂.2⟩
        have f₁ : τ.1.IsFaceOf σ₁.1 := Φ.inf_isFaceOf_left σ₁.2 σ₂.2
        have f₂ : τ.1.IsFaceOf σ₂.1 := Φ.inf_isFaceOf_right σ₁.2 σ₂.2
        have a₁ : (κ₁ ⊓ τ.1).IsFaceOf κ₁ := f₁.inf_of_le (hle σ₁ κ₁ h₁)
        have a₂ : (κ₂ ⊓ τ.1).IsFaceOf κ₂ := f₂.inf_of_le (hle σ₂ κ₂ h₂)
        have b₁ : κ₁ ⊓ τ.1 ∈ (Ψ τ).cones := by
          rw [hcompat σ₁ τ f₁]
          exact ⟨(Ψ σ₁).mem_of_isFaceOf h₁ a₁, inf_le_right⟩
        have b₂ : κ₂ ⊓ τ.1 ∈ (Ψ τ).cones := by
          rw [hcompat σ₂ τ f₂]
          exact ⟨(Ψ σ₂).mem_of_isFaceOf h₂ a₂, inf_le_right⟩
        have heq : κ₁ ⊓ κ₂ = (κ₁ ⊓ τ.1) ⊓ (κ₂ ⊓ τ.1) := by
          have h : κ₁ ⊓ κ₂ ≤ τ.1 := inf_le_inf (hle σ₁ κ₁ h₁) (hle σ₂ κ₂ h₂)
          exact le_antisymm (le_inf (le_inf inf_le_left h) (le_inf inf_le_right h))
            (inf_le_inf inf_le_left inf_le_left)
        rw [heq]
        exact ((Ψ τ).inf_isFaceOf_left b₁ b₂).trans a₁ }
  refine ⟨F, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro κ hκ
    obtain ⟨σ, h⟩ := Set.mem_iUnion.1 hκ
    exact ⟨σ.1, σ.2, hle σ κ h⟩
  · ext x
    rw [F.mem_support, Φ.mem_support]
    constructor
    · rintro ⟨κ, hκ, hx⟩
      obtain ⟨σ, h⟩ := Set.mem_iUnion.1 hκ
      exact ⟨σ.1, σ.2, hle σ κ h hx⟩
    · rintro ⟨σ, hσ, hx⟩
      have h : x ∈ (Ψ ⟨σ, hσ⟩).support := by rwa [hsupp]
      obtain ⟨κ, hκ, hxκ⟩ := (Ψ ⟨σ, hσ⟩).mem_support.1 h
      exact ⟨κ, Set.mem_iUnion.2 ⟨_, hκ⟩, hxκ⟩
  · intro σ
    ext κ
    constructor
    · rintro ⟨hκ, hκσ⟩
      obtain ⟨σ', h⟩ := Set.mem_iUnion.1 hκ
      let τ : Φ.cones := ⟨σ.1 ⊓ σ'.1, Φ.inf_mem σ.2 σ'.2⟩
      have h1 : κ ∈ (Ψ τ).cones := by
        rw [hcompat σ' τ (Φ.inf_isFaceOf_right σ.2 σ'.2)]
        exact ⟨h, le_inf hκσ (hle σ' κ h)⟩
      rw [hcompat σ τ (Φ.inf_isFaceOf_left σ.2 σ'.2)] at h1
      exact h1.1
    · intro h
      exact ⟨Set.mem_iUnion.2 ⟨σ, h⟩, hle σ κ h⟩
  · intro hreg
    rw [Fan.isRegular_iff]
    intro κ hκ
    obtain ⟨σ, h⟩ := Set.mem_iUnion.1 hκ
    exact Fan.isRegular_iff.1 (hreg σ) κ h

end HodgeAtoms
