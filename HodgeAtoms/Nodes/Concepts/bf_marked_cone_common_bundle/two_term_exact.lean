module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import StacksFrontier.Algebra.Homology.MappingConeDegreewiseIso

public section

open CategoryTheory CategoryTheory.Limits CochainComplex

namespace HodgeAtoms.Stack

universe u v

/-- The three nonzero terms of the cone of a two-term quasi-isomorphism,
with the sign on the first term chosen for the roof extension. -/
theorem shortExact_of_twoTerm_quasiIso {A : Type u} [Category.{v} A] [Abelian A]
    {K C : CochainComplex A ℤ} (s : K ⟶ C) [QuasiIso s]
    (hK : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (K.X i))
    (hC : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (C.X i)) :
    ∃ w : biprod.lift (K.d 0 1) (-s.f 0) ≫ biprod.desc (s.f 1) (C.d 0 1) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  have w : biprod.lift (K.d 0 1) (-s.f 0) ≫ biprod.desc (s.f 1) (C.d 0 1) = 0 := by
    rw [biprod.lift_desc, Preadditive.neg_comp, s.comm, add_neg_cancel]
  refine ⟨w, ?_⟩
  let M := mappingCone s
  have ac : M.Acyclic := (quasiIso_iff_acyclic_mappingCone s).mp inferInstance
  have hl : IsZero (M.X (-2)) :=
    (mappingCone.isZero_X_iff s (-2)).mpr
      ⟨hK _ (by decide) (by decide), hC _ (by decide) (by decide)⟩
  have hr : IsZero (M.X 2) :=
    (mappingCone.isZero_X_iff s 2).mpr
      ⟨hK _ (by decide) (by decide), hC _ (by decide) (by decide)⟩
  have se : (M.sc' (-1) 0 1).ShortExact := by
    have l := (M.exactAt_iff' (-2) (-1) 0 (by simp) (by simp)).mp (ac (-1))
    have r := (M.exactAt_iff' 0 1 2 (by simp) (by simp)).mp (ac 1)
    exact
      { exact := (M.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp (ac 0)
        mono_f := (ShortComplex.exact_iff_mono (M.sc' (-2) (-1) 0)
              (hl.eq_of_src _ _)).mp l
        epi_g := (ShortComplex.exact_iff_epi (M.sc' 0 1 2)
              (hr.eq_of_tgt _ _)).mp r }
  let a := (mappingCone.inl s).v 0 (-1) (by decide)
  let b := (mappingCone.inl s).v 1 0 (by decide)
  let c := (mappingCone.inr s).f 0
  let d := (mappingCone.inr s).f 1
  have : IsIso a := Stacks.CochainComplex.mappingCone.isIso_inl_v s 0 (-1)
    (by decide) (hC _ (by decide) (by decide))
  have : IsIso d := Stacks.CochainComplex.mappingCone.isIso_inr_f s 1
    (hK _ (by decide) (by decide))
  let e : K.X 1 ⊞ C.X 0 ≅ M.X 0 :=
    { hom := biprod.desc b c
      inv := biprod.lift ((mappingCone.fst s).val.v 0 1 (by decide))
        ((mappingCone.snd s).v 0 0 (add_zero 0))
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [b, c]
        · apply biprod.hom_ext <;> simp [b, c]
      inv_hom_id := by
        apply mappingCone.ext_from s 1 0 (by decide)
        · simp [M, b, c, biprod.lift_desc, Preadditive.comp_add]
        · simp [M, b, c, biprod.lift_desc, Preadditive.comp_add] }
  have l : (-a) ≫ M.d (-1) 0 = biprod.lift (K.d 0 1) (-s.f 0) ≫ e.hom := by
    change (-a) ≫ M.d (-1) 0 = _ ≫ biprod.desc b c
    have ha : a ≫ M.d (-1) 0 = s.f 0 ≫ c - K.d 0 1 ≫ b :=
      mappingCone.inl_v_d s 0 (-1) 1 (by decide) (by decide)
    rw [Preadditive.neg_comp, ha, neg_sub, biprod.lift_desc, Preadditive.neg_comp,
      sub_eq_add_neg]
  have r : e.hom ≫ M.d 0 1 = biprod.desc (s.f 1) (C.d 0 1) ≫ d := by
    change biprod.desc b c ≫ _ = _
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc]
      exact (mappingCone.inl_v_d s 1 0 2 (by decide) (by decide)).trans
        (by rw [(hK 2 (by decide) (by decide)).eq_of_tgt (K.d 1 2) 0, zero_comp, sub_zero])
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc]
      exact mappingCone.inr_f_d s 0 1
  exact (ShortComplex.shortExact_iff_of_iso
    (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ w) (S₂ := M.sc' (-1) 0 1)
      (-(asIso a)) e (asIso d) l r)).mpr se

end HodgeAtoms.Stack
