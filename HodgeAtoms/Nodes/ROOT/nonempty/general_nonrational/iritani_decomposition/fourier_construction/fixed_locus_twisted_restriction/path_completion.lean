module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_spectrum

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
open HodgeAtoms.BigJAssembly

variable {C : Type*} [Category* C] [Preadditive C]
variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Simultaneously square the two operators any number of times. -/
theorem bigJFixed_path_power {B D : C} {a : B ⟶ B} {b : D ⟶ D}
    {d : B ⟶ D} {L : List C} (h : BigJFixedMovingPath L d a b) (n : ℕ) :
    BigJFixedMovingPath L d ((fun v : B ⟶ B => v ≫ v)^[n] a)
      ((fun v : D ⟶ D => v ≫ v)^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact bigJFixed_path_square ih

/-- Starting with a generalized summand, produce both the propagated
summand and the path on the two summands with its precise comparison map. -/
theorem bigJFixed_path_completion {B D X : C} {a : B ⟶ B} {b : D ⟶ D}
    {d : B ⟶ D} {L : List C} (h : BigJFixedMovingPath L d a b) (n : ℕ)
    (P : Retract X B) (hp : bigJFixed_spectral_retract ((fun v : B ⟶ B => v ≫ v)^[n] a) P) :
    ∃ (Y : C) (T : Retract Y D),
      bigJFixed_spectral_retract ((fun v : D ⟶ D => v ≫ v)^[L.length + n] b) T ∧
      TrianglePath L (P.i ≫ d ≫ T.r) := by
  have h' := bigJFixed_path_power h n
  obtain ⟨Y,T,ht⟩ := bigJFixed_path_spectrum h' P hp
  rw [← Function.iterate_add_apply] at ht
  have hh := bigJFixed_spectral_iterate hp L.length
  rw [← Function.iterate_add_apply] at hh
  obtain ⟨pi,pr,pu⟩ := (bigJFixed_spectral_retract_iff ..).mp hh
  obtain ⟨ti,tr,tu⟩ := (bigJFixed_spectral_retract_iff ..).mp ht
  exact ⟨Y,T,ht,bigJFixed_path_restrict (bigJFixed_path_power h (L.length+n)) P T
    pi pr pu ti tr tu⟩

end HodgeAtoms.Stack
