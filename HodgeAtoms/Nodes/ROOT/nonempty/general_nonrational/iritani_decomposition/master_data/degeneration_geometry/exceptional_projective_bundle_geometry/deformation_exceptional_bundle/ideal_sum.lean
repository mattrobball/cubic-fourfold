module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false

/-- The two inclusions into the sum of two ideal sheaves are jointly epic. -/
theorem idealSumSheaf_epi {Y : Scheme} (A J : Y.IdealSheafData) :
    Epi (biprod.desc (A.sheafHomOfLE (le_sup_left : A ≤ A ⊔ J))
      (J.sheafHomOfLE le_sup_right)) := by
  let K := A ⊔ J
  let i := A.sheafHomOfLE (show A ≤ K from le_sup_left)
  let j := J.sheafHomOfLE (show J ≤ K from le_sup_right)
  let d := biprod.desc i j
  apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U hU s
  let V : Y.affineOpens := ⟨U, hU⟩
  have hs := K.sheafι_app_mem U s
  rw [K.sections_eq_ideal V] at hs
  change _ ∈ A.ideal V ⊔ J.ideal V at hs
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hs
  have ha' : a ∈ A.sections U := by rwa [A.sections_eq_ideal V]
  have hb' : b ∈ J.sections U := by rwa [J.sections_eq_ideal V]
  let x := A.sectionMk a ha'
  let y := J.sectionMk b hb'
  refine ⟨Scheme.Modules.Hom.app (biprod.inl : A.sheaf ⟶ A.sheaf ⊞ J.sheaf) U x +
    Scheme.Modules.Hom.app (biprod.inr : J.sheaf ⟶ A.sheaf ⊞ J.sheaf) U y, ?_⟩
  apply K.sheafι_app_injective U
  change Scheme.Modules.Hom.app K.sheafι U (Scheme.Modules.Hom.app d U _) = _
  rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app,
    show biprod.inl ≫ d = i from biprod.inl_desc _ _,
    show biprod.inr ≫ d = j from biprod.inr_desc _ _, map_add]
  simp only [i, j, x, y, Scheme.IdealSheafData.sheafι_app_sheafHomOfLE_app,
    Scheme.IdealSheafData.sheafι_app_sectionMk]
  exact hab

/-- If a test scheme kills one ideal and preserves the other as a submodule,
any further pullback along it separates the first summand from the second. -/
theorem pullbackIdealSummand_separates {Y U Z : Scheme} (A J K : Y.IdealSheafData)
    (ha : A ≤ K) (hj : J ≤ K) (hK : K = A ⊔ J)
    (g : U ⟶ Y) (u : Z ⟶ U) (f : Z ⟶ Y) (hf : f = u ≫ g)
    (hmono : Mono ((Scheme.Modules.pullback g).map A.sheafι)) (hzero : J.comap g = ⊥) :
    ∃ r : (Scheme.Modules.pullback f).obj K.sheaf ⟶ (Scheme.Modules.pullback f).obj A.sheaf,
      (Scheme.Modules.pullback f).map (A.sheafHomOfLE ha) ≫ r = 𝟙 _ ∧
      (Scheme.Modules.pullback f).map (J.sheafHomOfLE hj) ≫ r = 0 := by
  subst f
  let G := Scheme.Modules.pullback g
  let a := A.sheafHomOfLE ha
  let j := J.sheafHomOfLE hj
  have e : K.comap g = A.comap g := by
    rw [hK, Scheme.IdealSheafData.comap_sup, hzero, sup_bot_eq]
  let b := (K.comap g).sheafHomOfLE e.le
  have hb : b ≫ (A.comap g).sheafι = (K.comap g).sheafι :=
    (K.comap g).sheafHomOfLE_sheafι e.le
  have hm : Mono (A.pullbackSheafHom g ≫ (A.comap g).sheafι) := by
    rw [A.pullbackSheafHom_sheafι]
    have hm' : Mono (Scheme.Modules.pullbackObjUnitIso g).hom := inferInstance
    exact @mono_comp _ _ _ _ _ _ hmono _ hm'
  have : Mono (A.pullbackSheafHom g) := mono_of_mono _ (A.comap g).sheafι
  have := isIso_of_mono_of_epi (A.pullbackSheafHom g)
  let r := K.pullbackSheafHom g ≫ b ≫ inv (A.pullbackSheafHom g)
  have hr : r ≫ A.pullbackSheafHom g ≫ (A.comap g).sheafι =
      G.map K.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso g).hom := by
    unfold r
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, hb]
    exact K.pullbackSheafHom_sheafι g
  have har : G.map a ≫ r = 𝟙 _ := by
    apply (cancel_mono (A.pullbackSheafHom g ≫ (A.comap g).sheafι)).mp
    rw [Category.assoc, hr, ← Category.assoc, ← G.map_comp,
      A.sheafHomOfLE_sheafι, Category.id_comp, A.pullbackSheafHom_sheafι]
  have hjr : G.map j ≫ r = 0 := by
    apply (cancel_mono (A.pullbackSheafHom g ≫ (A.comap g).sheafι)).mp
    rw [Category.assoc, hr, ← Category.assoc, ← G.map_comp,
      J.sheafHomOfLE_sheafι, zero_comp]
    have hz : IsZero (J.comap g).sheaf := by
      rw [hzero]; exact Scheme.IdealSheafData.isZero_sheaf_bot
    rw [← J.pullbackSheafHom_sheafι, hz.eq_of_src (J.comap g).sheafι 0, comp_zero]
  let H := Scheme.Modules.pullback u
  let t := Scheme.Modules.pullbackComp u g
  refine ⟨t.inv.app K.sheaf ≫ H.map r ≫ t.hom.app A.sheaf, ?_, ?_⟩
  · rw [← Category.assoc, t.inv.naturality (A.sheafHomOfLE ha), Category.assoc,
      Functor.comp_map, ← Category.assoc (H.map _), ← H.map_comp, har, H.map_id,
      Category.id_comp, Iso.inv_hom_id_app]
  · rw [← Category.assoc, t.inv.naturality (J.sheafHomOfLE hj), Category.assoc,
      Functor.comp_map, ← Category.assoc (H.map _), ← H.map_comp, hjr, H.map_zero,
      zero_comp, comp_zero]

/-- For two ideals admitting complementary tests through which a morphism factors,
the sum of their pulled-back inclusions is an isomorphism. -/
theorem pullbackIdealSum_isIso {Y U V Z : Scheme} (A J : Y.IdealSheafData)
    (g : U ⟶ Y) (u : Z ⟶ U) (h : V ⟶ Y) (v : Z ⟶ V) (f : Z ⟶ Y)
    (hg : f = u ≫ g) (hh : f = v ≫ h)
    (hA : Mono ((Scheme.Modules.pullback g).map A.sheafι)) (hJ0 : J.comap g = ⊥)
    (hJ : Mono ((Scheme.Modules.pullback h).map J.sheafι)) (hA0 : A.comap h = ⊥)
    {M N P : Z.Modules}
    (a : M ≅ (Scheme.Modules.pullback f).obj A.sheaf)
    (b : N ≅ (Scheme.Modules.pullback f).obj J.sheaf)
    (c : (Scheme.Modules.pullback f).obj (A ⊔ J).sheaf ≅ P) :
    IsIso (biprod.desc
      (a.hom ≫ (Scheme.Modules.pullback f).map (A.sheafHomOfLE le_sup_left) ≫ c.hom)
      (b.hom ≫ (Scheme.Modules.pullback f).map (J.sheafHomOfLE le_sup_right) ≫ c.hom)) := by
  let F := Scheme.Modules.pullback f
  let i := A.sheafHomOfLE (le_sup_left : A ≤ A ⊔ J)
  let j := J.sheafHomOfLE (le_sup_right : J ≤ A ⊔ J)
  let d := biprod.desc (a.hom ≫ F.map i ≫ c.hom) (b.hom ≫ F.map j ≫ c.hom)
  have : Epi d := by
    have : Epi (biprod.desc i j) := idealSumSheaf_epi A J
    constructor
    intro Q x y e
    have hi : F.map i ≫ c.hom ≫ x = F.map i ≫ c.hom ≫ y := by
      apply (cancel_epi a.hom).mp
      simpa only [d, biprod.inl_desc_assoc, Category.assoc] using
        congrArg (fun k => biprod.inl ≫ k) e
    have hj : F.map j ≫ c.hom ≫ x = F.map j ≫ c.hom ≫ y := by
      apply (cancel_epi b.hom).mp
      simpa only [d, biprod.inr_desc_assoc, Category.assoc] using
        congrArg (fun k => biprod.inr ≫ k) e
    apply (cancel_epi c.hom).mp
    apply (cancel_epi (F.map (biprod.desc i j))).mp
    simp only [biprod.desc_eq, F.map_add, F.map_comp, Preadditive.add_comp,
      Category.assoc, hi, hj]
  obtain ⟨r, hir, hjr⟩ := pullbackIdealSummand_separates A J (A ⊔ J)
    le_sup_left le_sup_right rfl g u f hg hA hJ0
  obtain ⟨s, hjs, his⟩ := pullbackIdealSummand_separates J A (A ⊔ J)
    le_sup_right le_sup_left (sup_comm A J) h v f hh hJ hA0
  change F.map i ≫ r = 𝟙 _ at hir
  change F.map j ≫ r = 0 at hjr
  change F.map i ≫ s = 0 at his
  change F.map j ≫ s = 𝟙 _ at hjs
  have hr : d ≫ c.inv ≫ r ≫ a.inv = biprod.fst := by
    apply biprod.hom_ext'
    · simp only [d, biprod.inl_desc_assoc, biprod.inl_fst, Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [← Category.assoc (F.map i) r, hir, Category.id_comp, Iso.hom_inv_id]
    · simp only [d, biprod.inr_desc_assoc, biprod.inr_fst, Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [← Category.assoc (F.map j) r, hjr, zero_comp, comp_zero]
  have hs : d ≫ c.inv ≫ s ≫ b.inv = biprod.snd := by
    apply biprod.hom_ext'
    · simp only [d, biprod.inl_desc_assoc, biprod.inl_snd, Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [← Category.assoc (F.map i) s, his, zero_comp, comp_zero]
    · simp only [d, biprod.inr_desc_assoc, biprod.inr_snd, Category.assoc,
        Iso.hom_inv_id_assoc]
      rw [← Category.assoc (F.map j) s, hjs, Category.id_comp, Iso.hom_inv_id]
  have : Mono d := by
    constructor
    intro Q x y e
    apply biprod.hom_ext
    · rw [← hr, ← Category.assoc, e, Category.assoc]
    · rw [← hs, ← Category.assoc, e, Category.assoc]
  exact isIso_of_mono_of_epi d

/-- The ideal extended along a flat projection stays a submodule when
restricted along a map whose composite with the projection is flat. -/
theorem mono_pullback_comap_sheafι {X Y U : Scheme} (I : X.IdealSheafData)
    (p : Y ⟶ X) [Flat p] (g : U ⟶ Y) [Flat (g ≫ p)] :
    Mono ((Scheme.Modules.pullback g).map (I.comap p).sheafι) := by
  let G := Scheme.Modules.pullback g
  let t := Scheme.Modules.pullbackComp g p
  have m : Mono (((Scheme.Modules.pullback p) ⋙ G).map I.sheafι) := by
    apply (mono_comp_iff_of_mono _ (t.hom.app _)).mp
    rw [t.hom.naturality]
    exact (mono_comp_iff_of_isIso _ _).mpr (Functor.map_mono _ _)
  apply (mono_comp_iff_of_isIso (G.map (I.pullbackSheafHom p)) _).mp
  rw [← G.map_comp, I.pullbackSheafHom_sheafι, G.map_comp]
  exact (mono_comp_iff_of_mono _ _).mpr m

end HodgeAtoms
