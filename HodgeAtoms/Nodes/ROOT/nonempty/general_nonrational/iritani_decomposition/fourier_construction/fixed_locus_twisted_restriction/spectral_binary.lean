module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected_difference

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The normalization of a single node restricts to a signed normalization triangle
on the chosen character. The two restricted arrows commute with inclusion, so any
surviving marked evaluation still factors through the corresponding restriction. -/
theorem bigJFixed_spectral_binary {A B D Z X Y V : C}
    [HasBinaryBiproduct B D] [HasBinaryBiproduct X Y]
    {l : A ⟶ B} {r : A ⟶ D} {b : B ⟶ Z} {c : D ⟶ Z} {δ : Z ⟶ A⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift l r) (biprod.fst ≫ b - biprod.snd ≫ c) δ ∈ distTriang C)
    (x : A ⟶ A) (d : B ⟶ B) (e : D ⟶ D) (z : Z ⟶ Z)
    (hl : x ≫ l = l ≫ d) (hr : x ≫ r = r ≫ e)
    (hb : d ≫ b = b ≫ z) (hc : e ≫ c = c ≫ z) (hw : z ≫ δ = δ ≫ x⟦(1 : ℤ)⟧')
    (P : Retract X B) (Q : Retract Y D) (N : Retract V Z)
    (hP : bigJFixed_spectral_retract d P) (hQ : bigJFixed_spectral_retract e Q)
    (hN : bigJFixed_spectral_retract z N) :
    ∃ (W : C) (M : Retract W A) (w : V ⟶ W⟦(1 : ℤ)⟧),
      bigJFixed_spectral_retract (x ≫ x) M ∧
      M.i ≫ l = (M.i ≫ l ≫ P.r) ≫ P.i ∧ M.i ≫ r = (M.i ≫ r ≫ Q.r) ≫ Q.i ∧
      Triangle.mk (biprod.lift (M.i ≫ l ≫ P.r) (M.i ≫ r ≫ Q.r))
        (biprod.fst ≫ P.i ≫ b ≫ N.r - biprod.snd ≫ Q.i ≫ c ≫ N.r) w ∈ distTriang C := by
  have ha : x ≫ biprod.lift l r = biprod.lift l r ≫ biprod.map d e := by
    ext <;> simp [hl, hr]
  have hd : biprod.map d e ≫ (biprod.fst ≫ b - biprod.snd ≫ c) =
      (biprod.fst ≫ b - biprod.snd ≫ c) ≫ z := by
    simp [Preadditive.comp_sub, Preadditive.sub_comp, hb, hc]
  obtain ⟨R,hi,hp,hR⟩ := bigJFixed_selected_biprod P Q d e hP hQ
  obtain ⟨W,M,w,hM,hm,ht⟩ := bigJFixed_spectral_triangle h x (biprod.map d e) z ha hd hw R N hR hN
  obtain ⟨hdiff,hres⟩ := bigJFixed_selected_difference P Q R hi hp N b c
  obtain ⟨h₁,h₂⟩ := hres M (biprod.lift l r)
  have hv : M.i ≫ biprod.lift l r ≫ R.r = biprod.lift (M.i ≫ l ≫ P.r) (M.i ≫ r ≫ Q.r) := by
    apply biprod.hom_ext
    · rw [h₁]; simp
    · rw [h₂]; simp
  rw [hv, hi] at hm
  rw [hv, hdiff] at ht
  refine ⟨W,M,w,hM,?_,?_,ht⟩
  · simpa using congrArg (fun g => g ≫ biprod.fst) hm
  · simpa using congrArg (fun g => g ≫ biprod.snd) hm

end HodgeAtoms.Stack
