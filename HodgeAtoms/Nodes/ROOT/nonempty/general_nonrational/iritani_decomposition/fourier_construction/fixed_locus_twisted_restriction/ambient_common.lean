module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_etale

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Two pointed étale models on the legs of a common curve admit a simultaneous
affine neighbourhood. Both lifts are preserved by the same shrinking of the test. -/
theorem bigJFixed_ambient_common {D₁ D₂ T₁ T₂ Z S : Scheme.{0}}
    (k₁ : Z ⟶ D₁) (k₂ : Z ⟶ D₂) [Etale k₁] [Etale k₂]
    (g₁ : T₁ ⟶ D₁) (g₂ : T₂ ⟶ D₂) [Etale g₁] [Etale g₂]
    (a₁ : S ⟶ T₁) (a₂ : S ⟶ T₂) (l : S ⟶ Z)
    (h₁ : l ≫ k₁ = a₁ ≫ g₁) (h₂ : l ≫ k₂ = a₂ ≫ g₂) (x : S) :
    ∃ (B R : CommRingCat.{0}) (e : Spec R ⟶ S), IsOpenImmersion e ∧ x ∈ Set.range e ∧
      ∃ (u : Spec B ⟶ Z) (b₁ : Spec B ⟶ T₁) (b₂ : Spec B ⟶ T₂), Etale u ∧ Etale b₁ ∧
        Etale b₂ ∧ u ≫ k₁ = b₁ ≫ g₁ ∧ u ≫ k₂ = b₂ ≫ g₂ ∧
        ∃ w : Spec R ⟶ Spec B, w ≫ u = e ≫ l ∧ w ≫ b₁ = e ≫ a₁ ∧ w ≫ b₂ = e ≫ a₂ := by
  obtain ⟨B,R,e,he,hx,i,j,hi,hj,c,w,hw,hw'⟩ :=
    bigJFixed_common_etale (pullback.fst k₁ g₁) (pullback.fst k₂ g₂)
      (pullback.lift l a₁ h₁) (pullback.lift l a₂ h₂) (by simp) x
  refine ⟨B,R,e,he,hx,i ≫ pullback.fst _ _,i ≫ pullback.snd _ _,j ≫ pullback.snd _ _,
    inferInstance,inferInstance,inferInstance,?_,?_,w,?_,?_,?_⟩
  · rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [c, Category.assoc, pullback.condition, Category.assoc]
  · rw [← Category.assoc, hw, Category.assoc, pullback.lift_fst]
  · rw [← Category.assoc, hw, Category.assoc, pullback.lift_snd]
  · rw [← Category.assoc, hw', Category.assoc, pullback.lift_snd]
end HodgeAtoms.Stack
