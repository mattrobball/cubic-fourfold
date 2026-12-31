module

public import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseBlowUp
public import Hironaka.Scheme.BlowUp.ProductCenter

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The stalk map of a morphism is an isomorphism at a point over an open set on which the
morphism restricts to an isomorphism. -/
theorem isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] (x : (f ⁻¹ᵁ U : X.Opens)) : IsIso (f.stalkMap x.1) := by
  have hx : IsIso ((f ∣_ U).stalkMap x) := by
    have key {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (a : A) : IsIso (g.stalkMap a) :=
      inferInstance
    exact key (f ∣_ U) x
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_iso_iff
    (morphismRestrictStalkMap f U x)).mp hx

/-- A blowup is a local isomorphism at every point lying over the complement of its center. -/
theorem isIso_stalkMap_of_isBlowUp {X B : Scheme.{u}} {I : X.IdealSheafData} {π : B ⟶ X}
    (h : IsBlowUp I π) (x : B) (hx : π x ∉ (I.support : Set X)) : IsIso (π.stalkMap x) := by
  obtain ⟨e, he, -⟩ := h.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp I)
  have hxe : I.blowUpπ (e.hom x) ∉ (I.support : Set X) := by
    rw [← he] at hx
    simpa using hx
  have := Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hπ : IsIso (I.blowUpπ.stalkMap (e.hom x)) :=
    isIso_stalkMap_of_isIso_restrict I.blowUpπ I.support.compl ⟨e.hom x, hxe⟩
  have key {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] (a : A) : IsIso (g.stalkMap a) :=
    inferInstance
  subst he
  rw [Scheme.Hom.stalkMap_comp]
  exact IsIso.comp_isIso' hπ (key _ x)

/-- The identity is a blowup along an invertible ideal sheaf. -/
theorem isBlowUp_id_of_isInvertible {X : Scheme.{u}} {K : X.IdealSheafData}
    (hK : K.IsInvertible) : IsBlowUp K (𝟙 X) where
  admissible := by rwa [Scheme.IdealSheafData.comap_id]
  existsUnique_lift f _ := ⟨f, by simp, fun g hg => by simpa using hg⟩

/-- Multiplying a blowup center by an invertible ideal sheaf does not change a blowup sequence's
composite. -/
theorem isBlowUp_mul_composite {X : Scheme.{u}} (S : Scheme.BlowUpSequence X)
    {K J : X.IdealSheafData} (hK : K.IsInvertible) (hJ : IsBlowUp J S.composite) :
    IsBlowUp (K * J) S.composite := by
  have h := (isBlowUp_id_of_isInvertible hK).comp (J := J) (b' := S.composite)
    (by rwa [Scheme.IdealSheafData.comap_id])
    (by
      rw [Category.comp_id]
      exact Scheme.BlowUpSequence.isInvertible_comap_stageMap S hK _)
  simpa using h

/-- The zeroth partial composite of a blowup sequence is an isomorphism. -/
theorem isIso_stageMap_zero {X : Scheme.{u}} (S : Scheme.BlowUpSequence X) :
    IsIso (S.stageMap 0) := by
  cases S <;> exact inferInstanceAs (IsIso (𝟙 _))

/-- Away from earlier centers, the partial composite of a blowup sequence is a local
isomorphism. -/
theorem isIso_stalkMap_stageMap {X : Scheme.{u}} (S : Scheme.BlowUpSequence X)
    (Zc : Fin S.length → X.IdealSheafData)
    (hblow : ∀ i, IsBlowUp (S.center i) (S.step i))
    (hcenter : ∀ i, S.center i = (Zc i).comap (S.stageMap i.castSucc))
    (j : Fin (S.length + 1)) (x : S.stage j)
    (hx : ∀ i : Fin S.length, i.castSucc < j → S.stageMap j x ∉ ((Zc i).support : Set X)) :
    IsIso ((S.stageMap j).stalkMap x) := by
  induction j using Fin.induction with
  | zero =>
    have := isIso_stageMap_zero S
    infer_instance
  | succ i ih =>
    have hs := stageMap_succ S i
    have hy : S.stageMap i.castSucc (S.step i x) = S.stageMap i.succ x := by
      rw [hs]; simp
    have h1 : IsIso ((S.stageMap i.castSucc).stalkMap (S.step i x)) :=
      ih (S.step i x) fun l hl => by
        rw [hy]
        exact hx l (hl.trans (Fin.castSucc_lt_succ))
    have h2 : IsIso ((S.step i).stalkMap x) := by
      refine isIso_stalkMap_of_isBlowUp (hblow i) x ?_
      rw [hcenter i, Scheme.IdealSheafData.support_comap]
      intro hmem
      have hmem' : S.stageMap i.castSucc (S.step i x) ∈ ((Zc i).support : Set X) := hmem
      rw [hy] at hmem'
      exact hx i Fin.castSucc_lt_succ hmem'
    rw [hs, Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso' h1 h2

/-- A closed subscheme agreeing with a smooth one on an open set containing it is smooth. -/
theorem smooth_subschemeι_of_comap_eq {X T : Scheme.{u}} (f : X ⟶ T)
    {Z J : X.IdealSheafData} [Smooth (Z.subschemeι ≫ f)] (U : X.Opens)
    (hU : (J.support : Set X) ⊆ U) (hJ : J.comap U.ι = Z.comap U.ι) :
    Smooth (J.subschemeι ≫ f) := by
  have hsurj : Surjective (pullback.snd U.ι J.subschemeι) := by
    refine ⟨fun y => ?_⟩
    have hyU : J.subschemeι y ∈ U := hU (by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩)
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := U.ι) (g := J.subschemeι) (⟨_, hyU⟩ : U) y (by simp)
    exact ⟨z, hz⟩
  have hiso : IsIso (pullback.snd U.ι J.subschemeι) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  have hZ : Smooth ((Z.comap U.ι).subschemeι ≫ U.ι ≫ f) := by
    have h : (Z.comap U.ι).subschemeι ≫ U.ι ≫ f =
        (Z.comapIso U.ι).hom ≫ pullback.snd U.ι Z.subschemeι ≫ Z.subschemeι ≫ f := by
      rw [← Scheme.IdealSheafData.comapIso_hom_fst Z U.ι]
      simp
    rw [h]
    infer_instance
  rw [← hJ] at hZ
  have h : (J.comapIso U.ι).hom ≫ pullback.snd U.ι J.subschemeι ≫ J.subschemeι ≫ f =
      (J.comap U.ι).subschemeι ≫ U.ι ≫ f := by
    rw [← Scheme.IdealSheafData.comapIso_hom_fst J U.ι]
    simp
  rw [← h] at hZ
  have cancel {A B C : Scheme.{u}} (e : A ⟶ B) [IsIso e] (g : B ⟶ C) (h : Smooth (e ≫ g)) :
      Smooth g := by
    have hg : g = inv e ≫ e ≫ g := by simp
    rw [hg]
    infer_instance
  exact cancel (pullback.snd U.ι J.subschemeι) _ (cancel (J.comapIso U.ι).hom _ hZ)

end HodgeAtoms
