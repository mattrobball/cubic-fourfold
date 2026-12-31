module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import Hironaka.Scheme.BlowUp.Glue.Trivial
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-!
# A normalized blow-up is dominant
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The normalized blow-up of an integral scheme along an ideal is dominant. -/
theorem IsNormalizedBlowUp.isDominant {X X' : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) : IsDominant f := by
  have hblow := hf.isIntegral_blowUp
  have hint : IsIntegral X' := ((isNormalizedBlowUp_iff I f).mp hf).1
  have hη : genericPoint X ∉ I.support := by
    obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
      (show f (genericPoint X') ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨m, hm, hx⟩ := hf.exists_mem_generatorLocus ⟨W, hW⟩
      (Ideal.span_eq (I.ideal ⟨W, hW⟩)) (genericPoint X') hxW
    obtain ⟨O, -, hO⟩ := hf.exists_isAffineOpen_generatorLocus ⟨W, hW⟩ hm
    have hle : O ≤ f ⁻¹ᵁ W := fun y hy =>
      ((mem_generatorLocus_iff I f ⟨W, hW⟩ m y).mp (hO.le hy)).1
    have h1 := hf.appLE_ne_zero ⟨W, hW⟩ hm hO.le ⟨_, hO.ge hx⟩ hle
    have h2 : m ≠ 0 := by
      rintro rfl
      exact h1 (map_zero _)
    have h3 : (X.basicOpen m : Set X).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro h4
      exact h2 ((basicOpen_eq_bot_iff m).mp (TopologicalSpace.Opens.ext h4))
    have h4 : genericPoint X ∈ X.basicOpen m :=
      (genericPoint_spec X).mem_open_set_iff (X.basicOpen m).isOpen |>.mpr
        (by rwa [Set.univ_inter])
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨W, hW⟩) (X.basicOpen_le m h4)]
    intro h5
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp h5 m hm h4
  obtain ⟨y, hy⟩ := exists_π_eq_of_notMem_support I hη
  obtain ⟨-, -, ν, -, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hν : IsDominant ν := hbir.isDominant
  have hπ : IsDominant I.blowUpπ := by
    refine ⟨fun x => ?_⟩
    have h1 : closure {genericPoint X} ⊆ closure (Set.range I.blowUpπ) :=
      closure_mono (Set.singleton_subset_iff.mpr ⟨y, hy⟩)
    exact h1 ((genericPoint_spec X).def.ge trivial)
  rw [← hfac]
  infer_instance

end HodgeAtoms
