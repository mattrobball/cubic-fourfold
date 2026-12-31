module
public import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
namespace HodgeAtoms.Stack

/-- A map invertible in degrees minus two and minus one identifies the
bottom term of the good truncation with the target quotient by boundaries. -/
theorem exists_opcyclesTruncationIso {E : Type*} [Category* E] [Abelian E]
    {H T : CochainComplex E ℤ} (q : H ⟶ T) (h₂ : IsIso (q.f (-2))) (h₁ : IsIso (q.f (-1))) :
    ∃ e : (H.truncGE (-1)).X (-1) ≅ T.opcycles (-1),
      (H.πTruncGE (-1)).f (-1) ≫ e.hom = q.f (-1) ≫ T.pOpcycles (-1) := by
  have hi : IsIso (opcyclesMap q (-1)) := by
    apply ShortComplex.isIso_opcyclesMap_of_isIso_of_epi'
      ((shortComplexFunctor E (up ℤ) (-1)).map q) h₁
    change Epi (q.f ((up ℤ).prev (-1)))
    rw [(up ℤ).prev_eq' (show (up ℤ).Rel (-2) (-1) from rfl)]
    infer_instance
  let a := embeddingUpIntGE (-1)
  have ha : a.f 0 = -1 := by simp [a]
  have hb : a.BoundaryGE 0 := by simp [a, boundaryGE_embeddingUpIntGE_iff]
  let e := HomologicalComplex.truncGEXIsoOpcycles H a ha hb
  refine ⟨e ≪≫ asIso (opcyclesMap q (-1)), ?_⟩
  rw [Iso.trans_hom, asIso_hom, ← p_opcyclesMap, ← Category.assoc]
  suffices (H.πTruncGE (-1)).f (-1) = H.pOpcycles (-1) ≫ e.inv by simp [this]
  unfold CochainComplex.πTruncGE HomologicalComplex.πTruncGE
  rw [a.liftExtend_f _ _ ha, H.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv a ha hb]
  simp [e, a, HomologicalComplex.truncGEXIsoOpcycles]

/-- Transport the bottom homology kernel sequence to good truncation
along a map invertible immediately below degree zero. -/
theorem exists_truncatedConeKernel {E : Type*} [Category* E] [Abelian E]
    {H T : CochainComplex E ℤ} (q : H ⟶ T) (h₂ : IsIso (q.f (-2))) (h₁ : IsIso (q.f (-1)))
    (hz : IsZero (T.X 1)) (ht : IsZero (T.homology 0)) {M : E} (k : M ≅ T.homology (-1)) :
    let K := H.truncGE (-1)
    let π := H.πTruncGE (-1)
    ∃ (m : M ⟶ K.X (-1)) (r : K.X 0 ⟶ T.X 0) (e : K.X (-1) ≅ T.opcycles (-1)),
      π.f 0 ≫ r = q.f 0 ∧ π.f (-1) ≫ e.hom = q.f (-1) ≫ T.pOpcycles (-1) ∧
      m ≫ e.hom = k.hom ≫ T.homologyι (-1) ∧
      ∃ w : m ≫ K.d (-1) 0 ≫ r = 0, (ShortComplex.mk _ _ w).ShortExact := by
  intro K π
  obtain ⟨e, he⟩ := exists_opcyclesTruncationIso q h₂ h₁
  have hi : IsIso (π.f 0) := Stacks.CochainComplex.isIso_πTruncGE_f_of_lt H (-1) 0 (by decide)
  let r := inv (π.f 0) ≫ q.f 0
  have hr : π.f 0 ≫ r = q.f 0 := by simp [r]
  have epiπ : Epi (π.f (-1)) := by unfold π CochainComplex.πTruncGE; infer_instance
  have hd : K.d (-1) 0 ≫ r = e.hom ≫ T.fromOpcycles (-1) 0 := by
    rw [← cancel_epi (π.f (-1)), ← Category.assoc, π.comm, Category.assoc, hr,
      ← Category.assoc, he, Category.assoc, p_fromOpcycles, q.comm]
  let m := k.hom ≫ T.homologyι (-1) ≫ e.inv
  have hm : m ≫ e.hom = k.hom ≫ T.homologyι (-1) := by simp [m]
  have w : m ≫ K.d (-1) 0 ≫ r = 0 := by
    rw [hd, ← Category.assoc, hm, Category.assoc, homologyι_comp_fromOpcycles, comp_zero]
  refine ⟨m, r, e, hr, he, hm, w, ?_⟩
  have hex : (T.sc 0).Exact := (ShortComplex.exact_iff_isZero_homology _).mpr ht
  have hg : (T.sc 0).g = 0 := by
    change T.d 0 ((up ℤ).next 0) = 0
    rw [(up ℤ).next_eq' (show (up ℤ).Rel 0 1 from rfl)]
    exact hz.eq_of_tgt _ 0
  have ep := ((T.sc 0).exact_iff_epi hg).mp hex
  change Epi (T.d ((up ℤ).prev 0) 0) at ep
  rw [(up ℤ).prev_eq' (show (up ℤ).Rel (-1) 0 from rfl)] at ep
  have ep' : Epi (T.fromOpcycles (-1) 0) := epi_of_epi_fac (T.p_fromOpcycles (-1) 0)
  let S := ShortComplex.mk _ _ (T.homologyι_comp_fromOpcycles (-1) 0)
  have hs : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (T.homologyIsKernel (-1) 0 ((up ℤ).next_eq' (show (up ℤ).Rel (-1) 0 from rfl)))
      mono_f := inferInstanceAs (Mono (T.homologyι (-1)))
      epi_g := ep' }
  have i : ShortComplex.mk _ _ w ≅ S := ShortComplex.isoMk k e (Iso.refl _) hm.symm
    (by change e.hom ≫ T.fromOpcycles (-1) 0 = (K.d (-1) 0 ≫ r) ≫ 𝟙 _; rw [Category.comp_id]; exact hd.symm)
  exact ShortComplex.shortExact_of_iso i.symm hs
end HodgeAtoms.Stack
