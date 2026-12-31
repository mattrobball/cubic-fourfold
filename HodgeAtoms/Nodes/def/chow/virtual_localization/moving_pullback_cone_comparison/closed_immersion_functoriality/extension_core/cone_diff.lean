module
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public section
open CategoryTheory CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone DerivedCategory
namespace HodgeAtoms

theorem coneSpecialization_shiftCorrection {B : Type*} [Category* B] [Abelian B]
    {K L Y : CochainComplex B ℤ} (f : K ⟶ L) (z : Cochain K Y (-1)) (hz : δ (-1) 0 z = 0) :
    ∃ t : K⟦(1:ℤ)⟧ ⟶ Y, (inl f).comp (Cochain.ofHom
      ((show mappingCone f ⟶ K⟦(1:ℤ)⟧ from (triangle f).mor₃) ≫ t)) (add_zero (-1)) = z := by
  let c := Cocycle.mk (-z) 0 (by decide) (by rw [δ_neg,hz,neg_zero])
  let t : K⟦(1:ℤ)⟧ ⟶ Y := (Cocycle.equivHomShift' 1 (-1) (by decide)).symm c
  refine ⟨t,?_⟩
  ext p q hpq
  rw [Cochain.comp_v _ _ _ p q q hpq (add_zero q), Cochain.ofHom_v, HomologicalComplex.comp_f,
    inl_v_triangle_mor₃_f_assoc]
  change _ ≫ (c.val.leftShift 1 0 (by decide)).v q q (add_zero q) = _
  rw [Cochain.leftShift_v _ 1 0 _ q q (add_zero q) p hpq]
  simp [c]

theorem coneSpecialization_coneDiff {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a a' : K ⟶ X} {b b' : L ⟶ Y}
    (H : Homotopy (f ≫ b) (a ≫ d)) (H' : Homotopy (f ≫ b') (a' ≫ d))
    (ha : Homotopy a a') (hb : Homotopy b b') :
    ∃ t : K⟦(1 : ℤ)⟧ ⟶ Y, Q.map (mapOfHomotopy H) = Q.map (mapOfHomotopy H') +
      Q.map (show mappingCone f ⟶ K⟦(1 : ℤ)⟧ from (triangle f).mor₃) ≫ Q.map t ≫ Q.map (inr d) := by
  let z := Cochain.ofHomotopy H - Cochain.ofHomotopy H' +
    (Cochain.ofHomotopy ha).comp (Cochain.ofHom d) (add_zero _) -
    (Cochain.ofHom f).comp (Cochain.ofHomotopy hb) (zero_add _)
  have hz : δ (-1) 0 z = 0 := by
    unfold z
    rw [δ_sub, δ_add, δ_sub, δ_comp_zero_cochain _ _ _ (by decide),
      δ_zero_cochain_comp _ _ _ (by decide)]
    simp only [δ_ofHomotopy, δ_ofHom, Cochain.comp_zero, Cochain.zero_comp, smul_zero,
      Cochain.sub_comp, Cochain.comp_sub, ← Cochain.ofHom_comp]
    abel
  obtain ⟨t,ht⟩ := coneSpecialization_shiftCorrection f z hz
  let p : mappingCone f ⟶ K⟦(1 : ℤ)⟧ := (triangle f).mor₃
  let m := mapOfHomotopy H' + p ≫ t ≫ inr d
  have hh : Homotopy (mapOfHomotopy H) m := by
    refine descHomotopy f _ _ (-(Cochain.ofHomotopy ha).comp (inl d) (by lia))
       ((Cochain.ofHomotopy hb).comp (Cochain.ofHom (inr d)) (add_zero _)) ?_ ?_
    · rw [δ_neg, δ_comp _ _ _ 0 0 (-1) (by lia) (by lia) (by lia), δ_inl, δ_ofHomotopy,
          ← Cochain.comp_assoc_of_first_is_zero_cochain]
      have hc : (inl f).comp (Cochain.ofHom (p ≫ t ≫ inr d)) (add_zero _) =
          z.comp (Cochain.ofHom (inr d)) (add_zero _) := by
        rw [← ht, ← Category.assoc, Cochain.ofHom_comp, Cochain.comp_assoc _ _ _ (add_zero _) (add_zero _) (by lia)]
      simp only [m, Cochain.ofHom_add, Cochain.comp_add, hc, mapOfHomotopy, inl_desc,
        Int.reduceNeg, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
        Cochain.sub_comp, neg_add_rev, neg_neg, z, Cochain.add_comp,
        show (Cochain.equivHomotopy _ _ H).val = Cochain.ofHomotopy H from rfl,
        show (Cochain.equivHomotopy _ _ H').val = Cochain.ofHomotopy H' from rfl]
      rw [Cochain.ofHom_comp d (inr d), Cochain.comp_assoc _ _ _ (add_zero _) (add_zero _) (by lia)]
      abel
    · rw [δ_comp_zero_cochain _ _ _ (by lia),δ_ofHom,Cochain.comp_zero,zero_add,δ_ofHomotopy,Cochain.sub_comp]
      simp only [← Cochain.ofHom_comp, m, Preadditive.comp_add, triangleMapOfHomotopy_comm₂]
      simp [p]
  exact ⟨t, (DerivedCategory.Q_map_eq_of_homotopy _ hh).trans (by simp [m,p])⟩

end HodgeAtoms
