module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Transposing a null-homotopy along an adjunction

Let `F ⊣ G` be additive functors, let `S` and `T` be chain complexes and let `n` be a map from `F S`
to `T` whose components are the transposes of maps `k i : S i ⟶ G (T i)`. For a map `κ` from `T` to
a cochain complex `E` in degrees `≥ -1` and a null-homotopy of `n ≫ κ` with one component, the
defining equations are rewritten as equations between maps `S i ⟶ G (E j)`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Abelian 𝒜] [Abelian ℬ]

/-- The equations of a null-homotopy of `n ≫ κ`, transposed along the adjunction. -/
theorem exists_transposed_nullhomotopy {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} [F.Additive] (adj : F ⊣ G)
    (S : ChainComplex 𝒜 ℕ) (T : ChainComplex ℬ ℕ) (k : ∀ i, S.X i ⟶ G.obj (T.X i))
    (h₀ : ComplexShape.embeddingDownNat.f 0 = 0) (h₁ : ComplexShape.embeddingDownNat.f 1 = -1)
    (n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingDownNat) ⟶ T.extend ComplexShape.embeddingDownNat)
    (hn₀ : n.f 0 = F.map (S.extendXIso ComplexShape.embeddingDownNat h₀).hom ≫
      (adj.homEquiv _ _).symm (k 0) ≫ (T.extendXIso ComplexShape.embeddingDownNat h₀).inv)
    (hn₁ : n.f (-1) = F.map (S.extendXIso ComplexShape.embeddingDownNat h₁).hom ≫
      (adj.homEquiv _ _).symm (k 1) ≫ (T.extendXIso ComplexShape.embeddingDownNat h₁).inv)
    {E : CochainComplex ℬ ℤ} [E.IsStrictlyGE (-1)] (κ : T.extend ComplexShape.embeddingDownNat ⟶ E)
    (h : F.obj ((S.extend ComplexShape.embeddingDownNat).X 0) ⟶ E.X (-1))
    (e₁ : n.f (-1) ≫ κ.f (-1) =
      F.map ((S.extend ComplexShape.embeddingDownNat).d (-1) 0) ≫ h)
    (e₂ : n.f 0 ≫ κ.f 0 = h ≫ E.d (-1) 0) :
    ∃ (γ : T.X 1 ⟶ E.X (-1)) (δ : T.X 0 ⟶ E.X 0) (H : S.X 0 ⟶ G.obj (E.X (-1))),
      γ = (T.extendXIso ComplexShape.embeddingDownNat h₁).inv ≫ κ.f (-1) ∧
      γ ≫ E.d (-1) 0 = T.d 1 0 ≫ δ ∧ T.d 2 1 ≫ γ = 0 ∧
      k 1 ≫ G.map γ = S.d 1 0 ≫ H ∧ k 0 ≫ G.map δ = H ≫ G.map (E.d (-1) 0) := by
  have h₂ : ComplexShape.embeddingDownNat.f 2 = -2 := rfl
  let γ : T.X 1 ⟶ E.X (-1) := (T.extendXIso ComplexShape.embeddingDownNat h₁).inv ≫ κ.f (-1)
  let δ : T.X 0 ⟶ E.X 0 := (T.extendXIso ComplexShape.embeddingDownNat h₀).inv ≫ κ.f 0
  let η : F.obj (S.X 0) ⟶ E.X (-1) :=
    F.map (S.extendXIso ComplexShape.embeddingDownNat h₀).inv ≫ h
  have dT₁ := T.extend_d_eq ComplexShape.embeddingDownNat h₁ h₀
  have dT₂ := T.extend_d_eq ComplexShape.embeddingDownNat h₂ h₁
  have dS := S.extend_d_eq ComplexShape.embeddingDownNat h₁ h₀
  have a₁ : (adj.homEquiv _ _).symm (k 1) ≫ γ = F.map (S.d 1 0) ≫ η := by
    rw [hn₁, dS] at e₁
    simp only [Functor.map_comp, Category.assoc] at e₁
    exact (cancel_epi (F.map (S.extendXIso ComplexShape.embeddingDownNat h₁).hom)).1 e₁
  have a₂ : (adj.homEquiv _ _).symm (k 0) ≫ δ = η ≫ E.d (-1) 0 := by
    rw [hn₀] at e₂
    simp only [Category.assoc] at e₂
    apply (cancel_epi (F.map (S.extendXIso ComplexShape.embeddingDownNat h₀).hom)).1
    rw [e₂]
    simp only [η, Category.assoc]
    rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]
  refine ⟨γ, δ, adj.homEquiv _ _ η, rfl, ?_, ?_, ?_, ?_⟩
  · have c := κ.comm (-1) 0
    rw [dT₁] at c
    simp only [γ, δ, Category.assoc]
    rw [c]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · have c := κ.comm (-2) (-1)
    rw [dT₂, (E.isZero_of_isStrictlyGE (-1) (-2) (by omega)).eq_of_tgt (κ.f (-2)) 0,
      zero_comp] at c
    simp only [Category.assoc] at c
    apply (cancel_epi (T.extendXIso ComplexShape.embeddingDownNat h₂).hom).1
    rw [comp_zero]
    exact c.symm
  · apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
    exact a₁
  · apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm,
      Equiv.symm_apply_apply]
    exact a₂

end HodgeAtoms.Stack
