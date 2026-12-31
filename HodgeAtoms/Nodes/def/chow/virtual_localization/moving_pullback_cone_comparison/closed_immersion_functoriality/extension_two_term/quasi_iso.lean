module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Abelian.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option autoImplicit false

/-- **A map to a two-term complex is a quasi-isomorphism when it induces the cokernel in
degree `-1` and an isomorphism in degree `0`.** Let `K` be a cochain complex vanishing in
positive degrees and cohomologically vanishing below degree `-1`, and let `T` be a cochain
complex in degrees `-1` and `0`. If `ψ : K ⟶ T` has degree `-1` component the cokernel
projection of `K.d (-2) (-1)` followed by an isomorphism from that cokernel to `T.X (-1)`,
and degree `0` component an isomorphism, then `ψ` is a quasi-isomorphism: after canonical
truncation at `-1` it is an isomorphism in every degree. -/
theorem quasiIso_of_cokernel_truncation {C : Type*} [Category C] [Abelian C]
    {K T : CochainComplex C ℤ}
    (hKle : K.IsStrictlyLE 0) (hKge : K.IsGE (-1))
    (hTge : T.IsStrictlyGE (-1)) (hTle : T.IsStrictlyLE 0)
    (ψ : K ⟶ T) (e : cokernel (K.d (-2) (-1)) ≅ T.X (-1))
    (h1 : ψ.f (-1) = cokernel.π (K.d (-2) (-1)) ≫ e.hom)
    (h0 : IsIso (ψ.f 0)) : QuasiIso ψ := by
  classical
  have hTX2 : IsZero (T.X (-2)) :=
    (CochainComplex.isStrictlyGE_iff T (-1)).mp hTge (-2) (by norm_num)
  -- Naturality of truncation, read in each degree.
  have hnat : ∀ i : ℤ, (K.πTruncGE (-1)).f i ≫ (CochainComplex.truncGEMap ψ (-1)).f i =
      ψ.f i ≫ (T.πTruncGE (-1)).f i := fun i =>
    congrArg (fun φ => φ.f i) (CochainComplex.πTruncGE_naturality ψ (-1))
  -- The boundary component of `πTruncGE`.
  have hπf : ∀ Y : CochainComplex C ℤ, (Y.πTruncGE (-1)).f (-1) =
      Y.pOpcycles (-1) ≫ (Y.truncGEXIsoOpcycles (-1)).inv := fun Y => by
    change ((ComplexShape.embeddingUpIntGE (-1)).liftExtend
      (Y.restrictionToTruncGE' (ComplexShape.embeddingUpIntGE (-1)))
      (Y.restrictionToTruncGE'_hasLift (ComplexShape.embeddingUpIntGE (-1)))).f (-1) = _
    have hh : (ComplexShape.embeddingUpIntGE (-1)).f 0 = -1 := by simp
    rw [(ComplexShape.embeddingUpIntGE (-1)).liftExtend_f _ _ hh,
      Y.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv _ hh
        (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff])]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  -- The components of `πTruncGE` above the boundary are isomorphisms.
  have hπ0 : ∀ (Y : CochainComplex C ℤ) (i : ℤ), -1 < i → IsIso ((Y.πTruncGE (-1)).f i) :=
    fun Y i hi => by
      have hf : (ComplexShape.embeddingUpIntGE (-1)).f (i + 1).natAbs = i := by
        change -1 + ((i + 1).natAbs : ℤ) = i
        rw [Int.natAbs_of_nonneg (by omega)]
        omega
      have hb : ¬ (ComplexShape.embeddingUpIntGE (-1)).BoundaryGE (i + 1).natAbs := by
        rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
        simp [Int.natAbs_eq_zero]
        omega
      change IsIso (((ComplexShape.embeddingUpIntGE (-1)).liftExtend
        (Y.restrictionToTruncGE' (ComplexShape.embeddingUpIntGE (-1)))
        (Y.restrictionToTruncGE'_hasLift (ComplexShape.embeddingUpIntGE (-1)))).f i)
      rw [(ComplexShape.embeddingUpIntGE (-1)).isIso_liftExtend_f_iff _ _ hf]
      exact Y.isIso_restrictionToTruncGE' _ _ hb
  -- The cokernel projection is the opcycles projection followed by an isomorphism.
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hker : (K.sc (-1)).f ≫ cokernel.π (K.d (-2) (-1)) = 0 := by
    have h1 : (K.sc (-1)).f = K.d ((ComplexShape.up ℤ).prev (-1)) (-1) := rfl
    rw [h1]
    have h2 : ∀ a : ℤ, a = -2 → K.d a (-1) ≫ cokernel.π (K.d (-2) (-1)) = 0 := by
      intro a ha
      subst ha
      exact cokernel.condition _
    exact h2 _ hprev
  set w : K.opcycles (-1) ⟶ cokernel (K.d (-2) (-1)) :=
    (K.sc (-1)).descOpcycles (cokernel.π (K.d (-2) (-1))) hker with hwdef
  have hker2 : K.d (-2) (-1) ≫ K.pOpcycles (-1) = 0 :=
    HomologicalComplex.d_pOpcycles K (-2) (-1)
  set winv : cokernel (K.d (-2) (-1)) ⟶ K.opcycles (-1) :=
    cokernel.desc (K.d (-2) (-1)) (K.pOpcycles (-1)) hker2 with hwinvdef
  have hπpK : cokernel.π (K.d (-2) (-1)) = K.pOpcycles (-1) ≫ w :=
    (CategoryTheory.ShortComplex.p_descOpcycles (K.sc (-1))
      (cokernel.π (K.d (-2) (-1))) hker).symm
  haveI : IsIso w := ⟨⟨winv, by
    apply (cancel_epi (K.pOpcycles (-1))).mp
    rw [← Category.assoc, ← hπpK, hwinvdef, cokernel.π_desc, Category.comp_id], by
    apply (cancel_epi (cokernel.π (K.d (-2) (-1)))).mp
    rw [← Category.assoc, hwinvdef, cokernel.π_desc, hwdef]
    show (K.sc (-1)).pOpcycles ≫
        (K.sc (-1)).descOpcycles (cokernel.π (K.d (-2) (-1))) hker =
      cokernel.π (K.d (-2) (-1)) ≫ 𝟙 _
    rw [CategoryTheory.ShortComplex.p_descOpcycles, Category.comp_id]⟩⟩
  have hdT : T.d (-2) (-1) = 0 := hTX2.eq_of_src _ _
  have hpT : IsIso (T.pOpcycles (-1)) :=
    T.isIso_pOpcycles (-2) (-1) (by simp) hdT
  have hpK : Epi (K.pOpcycles (-1)) := inferInstance
  -- The truncation map is an isomorphism in degree `-1`.
  have htruncm1 : IsIso ((CochainComplex.truncGEMap ψ (-1)).f (-1)) := by
    haveI := hpT
    have hcomp : IsIso ((K.truncGEXIsoOpcycles (-1)).inv ≫
        (CochainComplex.truncGEMap ψ (-1)).f (-1)) := by
      have heq := hnat (-1)
      rw [hπf K, hπf T, h1, hπpK] at heq
      simp only [Category.assoc] at heq
      have heq2 := (cancel_epi (K.pOpcycles (-1))).mp heq
      rw [heq2]
      infer_instance
    haveI := hcomp
    exact IsIso.of_isIso_comp_left (K.truncGEXIsoOpcycles (-1)).inv _
  -- The truncation map is an isomorphism in degree `0`.
  have htrunc0 : IsIso ((CochainComplex.truncGEMap ψ (-1)).f 0) := by
    haveI := hπ0 K 0 (by norm_num)
    haveI := hπ0 T 0 (by norm_num)
    haveI := h0
    have heq := hnat 0
    haveI : IsIso ((K.πTruncGE (-1)).f 0 ≫ (CochainComplex.truncGEMap ψ (-1)).f 0) := by
      rw [heq]
      infer_instance
    exact IsIso.of_isIso_comp_left ((K.πTruncGE (-1)).f 0) _
  -- In other degrees both truncations vanish.
  have htruncOther : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsIso ((CochainComplex.truncGEMap ψ (-1)).f i) := by
    intro i hi1 hi0
    have hKi : IsZero ((K.truncGE (-1)).X i) := by
      by_cases hi : i < -1
      · exact HomologicalComplex.isZero_X_of_isStrictlySupported (K.truncGE (-1))
          (ComplexShape.embeddingUpIntGE (-1)) _
          (by
            intro j hj
            change -1 + (j : ℤ) = i at hj
            omega)
      · have hi0' : 0 < i := by omega
        exact ((CochainComplex.isStrictlyLE_iff K 0).mp hKle i hi0').of_iso
          (K.truncGEXIso (-1) i (by lia))
    have hTi : IsZero ((T.truncGE (-1)).X i) := by
      by_cases hi : i < -1
      · exact HomologicalComplex.isZero_X_of_isStrictlySupported (T.truncGE (-1))
          (ComplexShape.embeddingUpIntGE (-1)) _
          (by
            intro j hj
            change -1 + (j : ℤ) = i at hj
            omega)
      · have hi0' : 0 < i := by omega
        exact ((CochainComplex.isStrictlyLE_iff T 0).mp hTle i hi0').of_iso
          (T.truncGEXIso (-1) i (by lia))
    exact ⟨⟨0, hKi.eq_of_src _ _, hTi.eq_of_src _ _⟩⟩
  haveI : ∀ i : ℤ, IsIso ((CochainComplex.truncGEMap ψ (-1)).f i) := fun i => by
    by_cases h1' : i = -1
    · subst h1'
      exact htruncm1
    · by_cases h0' : i = 0
      · subst h0'
        exact htrunc0
      · exact htruncOther i h1' h0'
  have htruncIso : IsIso (CochainComplex.truncGEMap ψ (-1)) :=
    HomologicalComplex.Hom.isIso_of_components _
  have hge : ∀ i : ℤ, -1 ≤ i → QuasiIsoAt ψ i := by
    haveI := htruncIso
    have hq : QuasiIso (CochainComplex.truncGEMap ψ (-1)) := inferInstance
    exact fun i hi => (CochainComplex.quasiIso_truncGEMap_iff ψ (-1)).mp hq i hi
  constructor
  intro i
  by_cases hi : -1 ≤ i
  · exact hge i hi
  · haveI := hKge
    haveI := hTge
    have hKh : IsZero (K.homology i) :=
      (K.exactAt_of_isGE (-1) i (by omega)).isZero_homology
    have hTh : IsZero (T.homology i) :=
      (T.exactAt_of_isGE (-1) i (by omega)).isZero_homology
    exact ⟨⟨0, hKh.eq_of_src _ _, hTh.eq_of_src _ _⟩⟩

end HodgeAtoms
