module
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.EnvelopeMapPresentation

public section
open CategoryTheory HomologicalComplex Limits
open DerivedCategory (Q)

namespace HodgeAtoms

/-- For a nonpositive source, equality after localization already gives a homotopy
between maps to a complex concentrated in degree minus one. -/
theorem coneSpecialization_singleHomotopy {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {K : CochainComplex B ℤ} [K.IsStrictlyLE 0] {J : B}
    {u v : K ⟶ (CochainComplex.singleFunctor B (-1)).obj J}
    (e : Q.map u = Q.map v) : Nonempty (Homotopy u v) := by
  let S := (CochainComplex.singleFunctor B (-1)).obj J
  obtain ⟨Z, t, ht, ⟨H⟩⟩ := Stacks.DerivedCategory.exists_quasiIso_homotopy_of_Q_map_eq e
  have r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have r' : (ComplexShape.up ℤ).Rel (-2) (-1) := by decide
  have h₀ : H.hom 0 (-1) ≫ Z.d (-1) 0 = 0 := by
    have h := H.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide), prevD_eq _ r,
      (K.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt (K.d 0 1) 0, zero_comp,
      zero_add, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      (S.isZero_of_isStrictlyLE (-1) 0 (by decide)).eq_of_tgt (u.f 0) 0,
      (S.isZero_of_isStrictlyLE (-1) 0 (by decide)).eq_of_tgt (v.f 0) 0,
      zero_comp, add_zero] at h
    exact h.symm
  have : IsIso (S.iCycles (-1)) := S.isIso_iCycles (-1) 0 (by simp) rfl
  have : IsIso (S.homologyπ (-1)) := S.isIso_homologyπ (-2) (-1) (by simp) rfl
  let a := inv (S.iCycles (-1)) ≫ S.homologyπ (-1) ≫ homologyMap t (-1)
  have ha : a ≫ Z.homologyι (-1) = t.f (-1) ≫ Z.pOpcycles (-1) := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, ← Category.assoc (S.homologyπ _),
      homologyπ_naturality, Category.assoc, homology_π_ι, ← Category.assoc (cyclesMap _ _),
      cyclesMap_i, Category.assoc, IsIso.inv_hom_id_assoc]
  let w := Z.liftCycles (H.hom 0 (-1)) 0 (by simp) h₀ ≫ Z.homologyπ (-1) ≫ inv a
  have hw : w ≫ a ≫ Z.homologyι (-1) = H.hom 0 (-1) ≫ Z.pOpcycles (-1) := by
    simp only [w, Category.assoc, IsIso.inv_hom_id_assoc, homology_π_ι, liftCycles_i_assoc]
  let s : ∀ i j : ℤ, K.X i ⟶ S.X j := fun i j =>
    if hi : i = 0 then
      if hj : j = -1 then eqToHom (congrArg K.X hi) ≫ w ≫ eqToHom (congrArg S.X hj.symm)
      else 0
    else 0
  refine ⟨⟨s, ?_, ?_⟩⟩
  · intro i j hij
    dsimp only [s]
    split_ifs with hi hj
    · subst i j
      exact (hij r).elim
    all_goals rfl
  · intro i
    by_cases hi : i = -1
    · subst i
      have hs : s 0 (-1) = w := by simp [s]
      have h := H.comm (-1)
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, dNext_eq _ r, prevD_eq _ r'] at h
      rw [dNext_eq _ r, prevD_eq _ r', hs, show s (-1) (-2) = 0 by simp [s], zero_comp, add_zero]
      apply (cancel_mono (a ≫ Z.homologyι (-1))).mp
      rw [Preadditive.add_comp, Category.assoc (K.d (-1) 0) w, hw, ha,
        ← Category.assoc (u.f (-1)), h]
      simp only [Preadditive.add_comp, Category.assoc, d_pOpcycles, comp_zero, add_zero]
    · rcases lt_or_gt_of_ne hi with h | h
      · exact (S.isZero_of_isStrictlyGE (-1) i h).eq_of_tgt _ _
      · exact (S.isZero_of_isStrictlyLE (-1) i h).eq_of_tgt _ _

end HodgeAtoms
