module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise
import StacksFrontier.AlgebraicGeometry.Quot.DerivedSectionsFunctor

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

namespace HodgeAtoms.Stack

/-- The canonical truncation of the corrected complex presents the original
arrow. The minus sign of the shifted cone is absorbed in the target isomorphism. -/
theorem mappingCocone_truncated_arrow_iso
    {C : Type*} [Category* C] [Abelian C]
    {K L M : CochainComplex C ℤ} [K.IsStrictlyLE 0]
    (e : K ⟶ L) (he : IsIso (homologyMap e 0))
    (hl : ∀ i : ℤ, i ≠ 0 → IsZero (L.X i))
    (hm : ∀ i : ℤ, i ≠ 0 → IsZero (M.X i))
    (m : L ⟶ M) :
    let A := ((mappingCocone (e ≫ m)).truncLE 1).truncGE 0
    ∃ (a : A.X 0 ≅ L.X 0) (b : A.X 1 ≅ M.X 0),
      A.d 0 1 ≫ b.hom = a.hom ≫ m.f 0 := by
  intro A
  let f := e ≫ m
  let B := mappingCocone f
  let p := mappingCocone.fst f
  have hp (i : ℤ) (hi : i ≤ 0) : IsIso (p.f i) := by
    refine ⟨(mappingCocone.inl f).v i i (add_zero i), ?_, mappingCocone.inl_v_fst_f f i⟩
    have h := mappingCocone.id_X f i (i + -1) rfl
    rw [(hm _ (by omega : i + -1 ≠ 0)).eq_of_tgt ((mappingCocone.snd f).v i _ rfl) 0,
      zero_comp, add_zero] at h
    exact h
  have hb : B.IsStrictlyLE 1 := by
    apply (B.isStrictlyLE_iff 1).mpr
    intro i hi
    rw [IsZero.iff_id_eq_zero, ← mappingCocone.id_X f i (i + -1) rfl]
    rw [(K.isZero_of_isStrictlyLE 0 i (by omega)).eq_of_tgt (p.f i) 0,
      (hm _ (by omega : i + -1 ≠ 0)).eq_of_tgt ((mappingCocone.snd f).v i _ rfl) 0,
      zero_comp, zero_comp, add_zero]
  let u := B.ιTruncLE 1
  have hu : IsIso u := (B.isIso_ιTruncLE_iff 1).mpr hb
  let v := (B.truncLE 1).πTruncGE 0
  have hv : IsIso (v.f 1) := Stacks.CochainComplex.isIso_πTruncGE_f_of_lt _ 0 1 (by decide)
  have hopp : IsIso (opcyclesMap p 0) := by
    apply ShortComplex.isIso_opcyclesMap_of_isIso_of_epi'
    · exact hp 0 le_rfl
    · change Epi (p.f ((ComplexShape.up ℤ).prev 0))
      rw [show (ComplexShape.up ℤ).prev 0 = -1 by simp]
      have := hp (-1) (by decide)
      infer_instance
  have hoe : IsIso (opcyclesMap e 0) := by
    have := K.isIso_homologyι 0 1 (by simp) ((K.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _)
    have := L.isIso_homologyι 0 1 (by simp) ((hl 1 (by decide)).eq_of_tgt _ _)
    have hc : IsIso (K.homologyι 0 ≫ opcyclesMap e 0) := by
      rw [← homologyι_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_left (K.homologyι 0) _
  have hL := L.isIso_pOpcycles (-1) 0 (by simp) ((hl (-1) (by decide)).eq_of_src _ _)
  let a : A.X 0 ≅ L.X 0 :=
    (B.truncLE 1).truncGEXIsoOpcycles 0 ≪≫ asIso (opcyclesMap u 0) ≪≫
      asIso (opcyclesMap p 0) ≪≫ asIso (opcyclesMap e 0) ≪≫ (asIso (L.pOpcycles 0)).symm
  have ha : v.f 0 ≫ a.hom = u.f 0 ≫ p.f 0 ≫ e.f 0 := by
    dsimp only [v, a, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
    rw [Stacks.CochainComplex.πTruncGE_f_zero, Category.assoc, Iso.inv_hom_id_assoc,
      p_opcyclesMap_assoc, p_opcyclesMap_assoc, p_opcyclesMap_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  let s := (mappingCocone.snd f).v 1 0 (by decide)
  have hs : IsIso s := by
    refine ⟨(mappingCocone.inr f).val.v 0 1 rfl, ?_, mappingCocone.inr_v_snd_v f 0 1 rfl⟩
    have h := mappingCocone.id_X f 1 0 (by decide)
    rw [(K.isZero_of_isStrictlyLE 0 1).eq_of_tgt ((mappingCocone.fst f).f 1) 0,
      zero_comp, zero_add] at h
    exact h
  have hneg : IsIso (-s) := ⟨-inv s, by simp, by simp⟩
  let b : A.X 1 ≅ M.X 0 := (asIso (v.f 1)).symm ≪≫ asIso (u.f 1) ≪≫ asIso (-s)
  refine ⟨a, b, ?_⟩
  have hd : B.d 0 1 ≫ (-s) = p.f 0 ≫ e.f 0 ≫ m.f 0 := by
    have h := mappingCocone.d_snd_v f 0
    rw [(hm _ (by decide : (0 : ℤ) + -1 ≠ 0)).eq_of_tgt
        ((mappingCocone.snd f).v 0 _ rfl) 0, zero_comp, sub_zero] at h
    rw [Preadditive.comp_neg, show B.d 0 1 ≫ s = _ from h]
    simp [p, f]
  have hv₀ : Epi (v.f 0) := by
    dsimp only [v]
    rw [Stacks.CochainComplex.πTruncGE_f_zero]
    infer_instance
  rw [← cancel_epi (v.f 0), ← Category.assoc, ← Category.assoc (v.f 0) a.hom, ha]
  dsimp only [b, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  rw [v.comm, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← u.comm, Category.assoc, hd]
  simp only [Category.assoc]

end HodgeAtoms.Stack
