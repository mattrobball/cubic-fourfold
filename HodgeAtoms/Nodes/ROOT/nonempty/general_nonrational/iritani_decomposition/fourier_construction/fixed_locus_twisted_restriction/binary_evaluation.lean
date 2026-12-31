module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalization_retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- In a signed normalization triangle the incoming arm evaluations suffice.
Equivariance and separation on each arm force the outgoing evaluation
identities and hence determine the evaluation on the projected fibre. -/
theorem bigJFixed_binary_evaluation
    {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
    {U V₁ V₂ Z Y₁ Y₂ D : C} {a : U ⟶ V₁ ⊞ V₂} {δ : Z ⟶ U⟦(1 : ℤ)⟧}
    {z₁ : V₁ ⟶ Z} {z₂ : V₂ ⟶ Z}
    (norm : Triangle.mk a (biprod.desc z₁ (-z₂)) δ ∈ distTriang C)
    (F : Retract Y₁ V₁) (G : Retract Y₂ V₂) (N : Retract D Z)
    (w₁ : Y₁ ⟶ D) (w₂ : Y₂ ⟶ D)
    (i₁ : F.i ≫ z₁ = w₁ ≫ N.i) (i₂ : G.i ≫ z₂ = w₂ ≫ N.i)
    (d₁ : V₁ ⟶ V₁) (d₂ : V₂ ⟶ V₂)
    (h₁ : d₁ ≫ F.r = 0) (h₂ : d₂ ≫ G.r = 0)
    (s₁ : Epi (d₁ + F.r ≫ F.i)) (s₂ : Epi (d₂ + G.r ≫ G.i))
    (e₁ : d₁ ≫ z₁ ≫ N.r = 0) (e₂ : d₂ ≫ z₂ ≫ N.r = 0) :
    ∃ (R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂)) (A : C) (P : Retract A U),
      R.r = biprod.map F.r G.r ∧ R.i = biprod.map F.i G.i ∧
      a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a ∧
      biprod.desc z₁ (-z₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂) ∧
      δ ≫ P.r⟦(1 : ℤ)⟧' ≫ P.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δ ∧
      R.i ≫ biprod.desc z₁ (-z₂) ≫ N.r = biprod.desc w₁ (-w₂) := by
  have r₁ : z₁ ≫ N.r = F.r ≫ w₁ := by
    apply (cancel_epi (d₁ + F.r ≫ F.i)).mp
    simp only [Preadditive.add_comp, e₁, reassoc_of% h₁, zero_comp, zero_add, Category.assoc,
      reassoc_of% i₁, N.retract, Category.comp_id, F.retract_assoc]
  have r₂ : z₂ ≫ N.r = G.r ≫ w₂ := by
    apply (cancel_epi (d₂ + G.r ≫ G.i)).mp
    simp only [Preadditive.add_comp, e₂, reassoc_of% h₂, zero_comp, zero_add, Category.assoc,
      reassoc_of% i₂, N.retract, Category.comp_id, G.retract_assoc]
  let R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂) :=
    ⟨biprod.map F.i G.i, biprod.map F.r G.r, by
      ext <;> simp⟩
  have hi : R.i ≫ biprod.desc z₁ (-z₂) = biprod.desc w₁ (-w₂) ≫ N.i := by
    apply biprod.hom_ext'
    · simp [R, i₁]
    · simp [R, i₂]
  have hr : biprod.desc z₁ (-z₂) ≫ N.r = R.r ≫ biprod.desc w₁ (-w₂) := by
    apply biprod.hom_ext'
    · simp [R, r₁]
    · simp [R, r₂]
  have hb : biprod.desc z₁ (-z₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂) := by
    rw [← Category.assoc, hr, Category.assoc, hi]
  obtain ⟨A,P,ha,hc⟩ := bigJFixed_normalization_retract norm R N hb
  exact ⟨R,A,P,rfl,rfl,ha,hb,hc,by rw [← Category.assoc, hi, Category.assoc,
    N.retract, Category.comp_id]⟩

end HodgeAtoms.Stack
