module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_normalization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singleton_triangle

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteBiproducts C]
  {A : C}

/-- With no nodes the restriction to the sole component is an isomorphism.
Its inverse transports the chosen summand and the node term is empty. -/
theorem bigJFixed_weight_single (B : Fin 1 → C) (Z : Fin 0 → C)
    (x : A ⟶ A) (d : ∀ i, B i ⟶ B i) (e : ∀ j, Z j ⟶ Z j)
    (r : ∀ i, A ⟶ B i) (b : ∀ j, B 0 ⟶ Z j) (c : ∀ j, B j.succ ⟶ Z j)
    (h : IsIso (r 0)) (hr : x ≫ r 0 = r 0 ≫ d 0) :
    bigJFixed_weight_normalization B Z x d e r b c := by
  refine (bigJFixed_weight_normalization_iff ..).mpr ⟨?_, ?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hr
  intro F N P Q hP _
  let M : Retract (F 0) A :=
    ⟨(P 0).i ≫ inv (r 0), r 0 ≫ (P 0).r, by simp⟩
  obtain ⟨s,δ,hs,ht⟩ := bigJFixed_singleton_triangle (F 0) F N (Iso.refl _)
  refine ⟨F 0,M,s,δ,?_,?_,ht _⟩
  · obtain ⟨hi,hp,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp (hP 0)
    change bigJFixed_spectral_retract x M
    apply (bigJFixed_spectral_retract_iff ..).mpr
    refine ⟨?_,?_,?_⟩
    · apply (cancel_mono (r 0)).mp
      simp only [M, Category.assoc, hr, IsIso.inv_hom_id_assoc, hi, zero_comp]
    · simp only [M, ← Category.assoc, hr, Category.assoc (r 0), hp, comp_zero]
    · have he : x + M.r ≫ M.i = r 0 ≫ (d 0 + (P 0).r ≫ (P 0).i) ≫ inv (r 0) := by
        simp only [M, Preadditive.add_comp, Preadditive.comp_add, ← Category.assoc,
          ← hr, Category.assoc x, IsIso.hom_inv_id, Category.comp_id]
      rw [he]
      infer_instance
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [M, hs]

end HodgeAtoms.Stack
