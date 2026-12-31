module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.hom_of_bounds
public section

open CategoryTheory HomologicalComplex DerivedCategory

namespace HodgeAtoms.Stack

/-- Localization preserves the set of chain maps across strict complementary bounds. -/
theorem bijective_Q_map_of_strict_bounds {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (K L : CochainComplex A ℤ) (n : ℤ)
    [K.IsStrictlyLE n] [L.IsStrictlyGE n] :
    Function.Bijective (fun f : K ⟶ L => DerivedCategory.Q.map f) := by
  have hk : K.d n (n+1) = 0 :=
    (K.isZero_of_isStrictlyLE n _ (by omega)).eq_of_tgt _ _
  have hl : L.d (n-1) n = 0 :=
    (L.isZero_of_isStrictlyGE n _ (by omega)).eq_of_src _ _
  have := K.isIso_iCycles n (n+1) (by simp) hk
  have := K.isIso_homologyι n (n+1) (by simp) hk
  have := L.isIso_homologyπ (n-1) n (by simp) hl
  let E := DerivedCategory.homologyFunctorFactors A n
  have h := ((E.app K).homCongr (E.app L)).bijective.comp
    (hom_of_bounds_bijective n (X := Q.obj K) (Y := Q.obj L))
  apply (Function.Bijective.of_comp_iff' h _).mp
  have he : ∀ f : K ⟶ L, (E.app K).inv ≫
      (DerivedCategory.homologyFunctor A n).map (Q.map f) ≫ (E.app L).hom =
        homologyMap f n := by
    intro f
    change E.inv.app K ≫ _ ≫ E.hom.app L = _
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    exact Iso.inv_hom_id_assoc (E.app K) _
  suffices hb : Function.Bijective (fun f : K ⟶ L => homologyMap f n) by
    simpa only [Function.comp_def, Iso.homCongr_apply, he] using! hb
  constructor
  · intro f g hfg
    change homologyMap f n = homologyMap g n at hfg
    apply HomologicalComplex.hom_ext
    intro i
    rcases lt_trichotomy i n with hi|rfl|hi
    · exact (L.isZero_of_isStrictlyGE n _ hi).eq_of_tgt _ _
    · apply (cancel_epi (K.iCycles i)).mp
      rw [← cyclesMap_i, ← cyclesMap_i]
      congr 1
      apply (cancel_mono (L.homologyπ i)).mp
      rw [← homologyπ_naturality, ← homologyπ_naturality, hfg]
    · exact (K.isZero_of_isStrictlyLE n _ hi).eq_of_src _ _
  · intro g
    let a := K.pOpcycles n ≫ inv (K.homologyι n) ≫ g
    let b := inv (L.homologyπ n) ≫ L.iCycles n
    let f : K ⟶ L := mkHomToSingle a (by intro i _; simp [a]) ≫
      mkHomFromSingle b (by intro i _; simp [b])
    have hf : f.f n = a ≫ b := by
      simp only [f, comp_f, mkHomToSingle_f, mkHomFromSingle_f, Category.assoc,
        Iso.inv_hom_id_assoc]
    refine ⟨f, ?_⟩
    change homologyMap f n = g
    apply (cancel_epi (K.homologyπ n)).mp
    rw [homologyπ_naturality]
    apply (cancel_mono (inv (L.homologyπ n) ≫ L.iCycles n)).mp
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, cyclesMap_i, hf, a, b]
    rw [← Category.assoc (K.iCycles n), ← homology_π_ι]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end HodgeAtoms.Stack
