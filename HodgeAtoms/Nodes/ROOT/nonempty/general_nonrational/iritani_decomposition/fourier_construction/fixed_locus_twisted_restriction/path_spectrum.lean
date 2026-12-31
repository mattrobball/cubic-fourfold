module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
open HodgeAtoms.BigJAssembly

variable {C : Type*} [Category* C] [Preadditive C]
variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Starting with a separated summand, one squaring per cut suffices
to separate the corresponding summand of the final operator. -/
theorem bigJFixed_path_spectrum {B D X : C} {a : B ⟶ B} {v : D ⟶ D}
    {d : B ⟶ D} {L : List C} (h : BigJFixedMovingPath L d a v)
    (P : Retract X B) (hp : bigJFixed_spectral_retract a P) :
    ∃ (Y : C) (Q : Retract Y D),
      bigJFixed_spectral_retract ((fun t : D ⟶ D => t ≫ t)^[L.length] v) Q := by
  induction L generalizing B D X with
  | nil =>
    cases h with
    | nil e he =>
      obtain ⟨hi,hr,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
      let Q : Retract X _ := ⟨P.i ≫ e.hom,e.inv ≫ P.r,by simp⟩
      refine ⟨X,Q,(bigJFixed_spectral_retract_iff ..).mpr ?_⟩
      have hv : e.inv ≫ a ≫ e.hom = v := by rw [he,e.inv_hom_id_assoc]
      change (P.i ≫ e.hom) ≫ v = 0 ∧ v ≫ e.inv ≫ P.r = 0 ∧
        IsIso (v + (e.inv ≫ P.r) ≫ P.i ≫ e.hom)
      refine ⟨by rw [Category.assoc,← he,← Category.assoc,hi,zero_comp],?_,?_⟩
      · rw [← hv,Category.assoc,Category.assoc,e.hom_inv_id_assoc,hr,comp_zero]
      · have hs : e.inv ≫ (a + P.r ≫ P.i) ≫ e.hom = v + (e.inv ≫ P.r) ≫ P.i ≫ e.hom := by
          rw [Preadditive.add_comp,Preadditive.comp_add,hv,Category.assoc,Category.assoc]
        rw [← hs]
        infer_instance
  | cons Z L ih =>
    cases h with
    | @cons K _ D' _ _ _ k d j r w _ v' _ W N hk hd hj lp lr il tail =>
      obtain ⟨pp,pr,ip⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
      obtain ⟨T,M,_,hi,hr,hu,_⟩ := bigJFixed_moving_cone W N P w a v'
        hk hd hj lp lr il pp pr ip
      rw [List.length_cons,Function.iterate_succ_apply]
      exact ih (bigJFixed_path_square tail) M ((bigJFixed_spectral_retract_iff ..).mpr ⟨hi,hr,hu⟩)

end HodgeAtoms.Stack
