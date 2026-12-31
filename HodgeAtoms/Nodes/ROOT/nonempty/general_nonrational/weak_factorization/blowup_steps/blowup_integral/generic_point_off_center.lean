module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

/-- For a proper smooth closed subscheme of an integral smooth complex scheme,
the generic point lies off the center, and every nonempty affine has a nonzero
element in the center ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral.generic_point_off_center"]
theorem HodgeAtoms.generic_point_off_center
    (Y : Scheme) [IsIntegral Y] [ConnectedSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of ℂ)) [Smooth f] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (I : Y.IdealSheafData) [Smooth (I.subschemeι ≫ f)]
    (hproper : ¬ IsIso I.subschemeι) :
    genericPoint Y ∉ I.supportSet ∧
      ∀ U : Y.affineOpens, Nonempty U.1 →
        ∃ a : Γ(Y, U.1), a ≠ 0 ∧ a ∈ I.ideal U := by
  have hηnot : genericPoint Y ∉ I.supportSet := by
    intro hη
    have htop : I.support = ⊤ := by
      apply le_antisymm le_top
      exact (genericPoint_spec Y).mem_closed_set_iff I.isClosed_supportSet |>.mp hη
    have hbot : I = ⊥ :=
      (Scheme.IdealSheafData.support_eq_top_iff).mp htop
    have hι : IsIso I.subschemeι := by
      rw [hbot]
      infer_instance
    exact hproper hι
  refine ⟨hηnot, ?_⟩
  intro U hU
  have hηU : genericPoint Y ∈ U.1 :=
    ((genericPoint_spec Y).mem_open_set_iff U.1.isOpen).2 (by simpa using hU)
  have hIdeal : I.ideal U ≠ ⊥ := by
    intro hbot
    have hzero : genericPoint Y ∈ Y.zeroLocus (U := U.1) (I.ideal U) := by
      rw [hbot]
      simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe]
      intro f hf
      have hf0 : f = 0 := by simpa using hf
      subst f
      simp
    exact hηnot ((I.mem_supportSet_iff_of_mem hηU).2 hzero)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff (I.ideal U)).mp hIdeal
  exact ⟨a, ha0, ha⟩
