module

public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import TauCeti.Geometry.Toric.Algebraic.Ray.Face

/-!
# The cones of a star subdivision, described by vectors

The star subdivision of a regular fan along a cone `σ` consists of the cones not containing `σ`
and the cones `γ + ℝ≥0 w`, where `w` is the sum of the primitive generators of `σ` and `γ` is a
face, not containing `σ`, of a cone containing `σ`.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i}
  {σ : PointedCone ℝ V}

/-- The cones of the star subdivision of a regular fan along a cone `σ`, in terms of the sum `w`
of the primitive generators of `σ`. -/
theorem mem_starSubdivisionAlong_iff (hΦ : Φ.IsRegular) (hσ : σ ∈ Φ.cones) {w : N}
    (hw : w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) {C : PointedCone ℝ V} :
    C ∈ (Φ.starSubdivisionAlong hΦ hσ).cones ↔ (C ∈ Φ.cones ∧ ¬ σ ≤ C) ∨
      ∃ τ ∈ Φ.cones, σ ≤ τ ∧ ∃ γ : PointedCone ℝ V, γ.IsFaceOf τ ∧ ¬ σ ≤ γ ∧
        C = γ ⊔ PointedCone.hull ℝ {i w} := by
  classical
  have hnone : ∀ {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones) (hστ : σ ≤ τ),
      starSubdivisionGenerator Φ.lattice
        (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
        (Φ.isToricCone hτ) none = w := by
    intro τ hτ hστ
    rw [ToricRay.faceFinset_eq_map (Φ.isFaceOf_of_le hτ hσ hστ) (PointedCone.IsFaceOf.refl σ),
      ← Option.map_none (f := ToricRay.faceEmbedding (Φ.isFaceOf_of_le hτ hσ hστ)),
      starSubdivisionGenerator_map_faceEmbedding, starSubdivisionGenerator_none, hw]
  rw [Fan.mem_starSubdivisionAlong_cones]
  constructor
  · rintro (h | ⟨τ, hτ, hστ, hC⟩)
    · exact Or.inl h
    obtain ⟨S, ⟨ρ₀, hρ₀, hρ₀S⟩, rfl⟩ := (Fan.mem_starSubdivision_cones _ _ _).1 hC
    have hreg := Fan.isRegular_iff.1 hΦ _ hτ
    have hn' : none ∉ S \ {none} := fun h => h.2 rfl
    have hγ := isFaceOf_starSubdivisionCone Φ.lattice
      (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg) hreg hn'
    have hσγ : ¬ σ ≤ starSubdivisionCone Φ.lattice
        (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
        hreg.toIsToricCone (S \ {none}) := by
      intro hle
      have h1 : ρ₀.toPointedCone ≤ σ := (ToricRay.mem_faceFinset _ _).1 hρ₀
      have h2 : i (primitiveGenerator Φ.lattice hreg.toIsToricCone ρ₀) ∈
          ((hreg.faceOrderIso Φ.lattice).symm {ρ | some ρ ∈ S \ {none}}).toPointedCone := by
        rw [← starSubdivisionCone_eq_faceOrderIso_symm Φ.lattice
          (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg) hreg hn']
        exact hle (h1 (primitiveGenerator_mem _ _ _))
      have h3 := (hreg.mem_faceOrderIso_iff Φ.lattice _ _).2 h2
      rw [OrderIso.apply_symm_apply] at h3
      exact hρ₀S h3.1
    by_cases hn : none ∈ S
    · refine Or.inr ⟨τ, hτ, hστ, _, hγ, hσγ, ?_⟩
      have hS : S = insert none (S \ {none}) := by simp [hn]
      have h1 : starSubdivisionCone Φ.lattice
          (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
          hreg.toIsToricCone S = starSubdivisionCone Φ.lattice
          (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
          hreg.toIsToricCone (insert none (S \ {none})) := congrArg _ hS
      rw [h1, starSubdivisionCone_def, starSubdivisionCone_def, Set.image_insert_eq,
        Set.image_insert_eq, hnone hτ hστ, sup_comm]
      exact Submodule.span_insert _ _
    · have hS : S \ {none} = S := by simp [hn]
      rw [hS] at hγ hσγ
      exact Or.inl ⟨Φ.mem_of_isFaceOf hτ hγ, hσγ⟩
  · rintro (h | ⟨τ, hτ, hστ, γ, hγ, hσγ, rfl⟩)
    · exact Or.inl h
    have hreg := Fan.isRegular_iff.1 hΦ _ hτ
    have hmem : ∀ ρ : ToricRay τ, ρ ∈ hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩ ↔
        i (primitiveGenerator Φ.lattice hreg.toIsToricCone ρ) ∈ γ :=
      fun ρ => hreg.mem_faceOrderIso_iff Φ.lattice _ ρ
    refine Or.inr ⟨τ, hτ, hστ, (Fan.mem_starSubdivision_cones _ _ _).2
      ⟨insert none (some '' (hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩)), ?_, ?_⟩⟩
    · obtain ⟨ρ, hρ, hρ'⟩ := ToricRay.exists_mem_faceFinset_not_le_of_not_le
        (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg (Φ.isToricCone hσ).salient hσγ
      refine ⟨ρ, hρ, fun h => hρ' ?_⟩
      have h1 : ρ ∈ hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩ := by simpa using h
      rw [IsRegularCone.faceOrderIso_apply, ToricRay.range_faceEmbedding] at h1
      exact h1
    · have h1 := IsRegularCone.faceOrderIso_symm_apply_toPointedCone Φ.lattice hreg
        (hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩)
      rw [OrderIso.symm_apply_apply] at h1
      have h2 : starSubdivisionGenerator Φ.lattice
          (ToricRay.faceFinset (Φ.isFaceOf_of_le hτ hσ hστ) (Φ.isToricCone hσ).fg)
          hreg.toIsToricCone '' (some '' (hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩)) =
          primitiveGenerator Φ.lattice hreg.toIsToricCone ''
            (hreg.faceOrderIso Φ.lattice ⟨γ, hγ⟩) := by
        rw [Set.image_image]
        exact Set.image_congr fun ρ _ => starSubdivisionGenerator_some _ _ _ ρ
      rw [starSubdivisionCone_def, Set.image_insert_eq, Set.image_insert_eq, hnone hτ hστ, h2,
        sup_comm]
      refine (Submodule.span_insert _ _).trans ?_
      exact congrArg (PointedCone.hull ℝ {i w} ⊔ ·) h1.symm

/-- The sum of the primitive generators of a cone of a fan lies in the cone, and in no cone of the
fan that does not contain it. -/
theorem sum_primitiveGenerator_mem (hσ : σ ∈ Φ.cones) {w : N}
    (hw : w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) :
    i w ∈ σ ∧ (∀ F : PointedCone ℝ V, F.IsFaceOf σ → i w ∈ F → σ ≤ F) ∧
      ∀ τ ∈ Φ.cones, i w ∈ τ → σ ≤ τ := by
  classical
  have hgen : ∀ ρ : ToricRay σ, i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) ∈ σ :=
    fun ρ => ρ.val.isFaceOf.le (primitiveGenerator_mem _ _ ρ)
  have hiw : i w = ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ)
      (Φ.isToricCone hσ).fg, i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) := by
    rw [hw, map_sum]
  have h1 : i w ∈ σ := hiw ▸ Submodule.sum_mem _ fun ρ _ => hgen ρ
  have h2 : ∀ F : PointedCone ℝ V, F.IsFaceOf σ → i w ∈ F → σ ≤ F := by
    intro F hF hwF
    have h3 : ∀ ρ : ToricRay σ, i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ) ∈ F := by
      intro ρ
      have hρ : ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg :=
        (ToricRay.mem_faceFinset _ _).2 ρ.val.isFaceOf.le
      rw [hiw, ← Finset.add_sum_erase _ _ hρ] at hwF
      rw [← one_smul ℝ (i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) ρ))] at hwF
      exact hF.mem_of_smul_add_mem (hgen ρ) (Submodule.sum_mem _ fun ρ' _ => hgen ρ') one_pos hwF
    calc σ = PointedCone.hull ℝ (i '' Set.range
          (primitiveGenerator Φ.lattice (Φ.isToricCone hσ))) :=
          ((Φ.isToricCone hσ).hull_primitiveGenerator Φ.lattice).symm
      _ ≤ F := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
          exact h3 ρ
  exact ⟨h1, h2, fun τ hτ hwτ =>
    (h2 _ (Φ.inf_isFaceOf_left hσ hτ) ⟨h1, hwτ⟩).trans inf_le_right⟩

end HodgeAtoms
