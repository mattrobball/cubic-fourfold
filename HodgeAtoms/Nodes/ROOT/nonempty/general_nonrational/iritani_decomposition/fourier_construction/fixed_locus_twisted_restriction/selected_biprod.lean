module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]
variable {A B X Y : C} [HasBinaryBiproduct X Y] [HasBinaryBiproduct A B]

/-- The biproduct of two selected summands is selected for the diagonal map. -/
theorem bigJFixed_selected_biprod (P : Retract X A) (Q : Retract Y B) (d : A ⟶ A) (e : B ⟶ B)
    (hP : bigJFixed_spectral_retract d P) (hQ : bigJFixed_spectral_retract e Q) :
    ∃ R : Retract (X ⊞ Y) (A ⊞ B), R.i = biprod.map P.i Q.i ∧ R.r = biprod.map P.r Q.r ∧
      bigJFixed_spectral_retract (biprod.map d e) R := by
  obtain ⟨hi, hp, hd⟩ := (bigJFixed_spectral_retract_iff d P).mp hP
  obtain ⟨hl, hr, he⟩ := (bigJFixed_spectral_retract_iff e Q).mp hQ
  refine ⟨⟨biprod.map P.i Q.i, biprod.map P.r Q.r, ?_⟩, rfl, rfl, (bigJFixed_spectral_retract_iff _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · ext <;> simp
  · change biprod.map P.i Q.i ≫ biprod.map d e = 0
    ext <;> simp [hi, hl]
  · change biprod.map d e ≫ biprod.map P.r Q.r = 0
    ext <;> simp [hp, hr]
  · have h : biprod.map d e + biprod.map P.r Q.r ≫ biprod.map P.i Q.i =
        biprod.map (d + P.r ≫ P.i) (e + Q.r ≫ Q.i) := by
      ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]
    change IsIso (biprod.map d e + biprod.map P.r Q.r ≫ biprod.map P.i Q.i)
    rw [h]
    exact (biprod.mapIso (asIso (d + P.r ≫ P.i)) (asIso (e + Q.r ≫ Q.i))).isIso_hom

end HodgeAtoms.Stack
