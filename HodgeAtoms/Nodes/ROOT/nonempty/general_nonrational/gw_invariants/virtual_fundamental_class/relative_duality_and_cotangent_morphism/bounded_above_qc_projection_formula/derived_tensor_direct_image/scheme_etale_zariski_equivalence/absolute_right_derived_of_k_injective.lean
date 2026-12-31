module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- K-injective replacements compute the total right derived functor of an additive functor
on unbounded complexes. Its comparison remains a right derived comparison after
postcomposition, because quasi-isomorphisms between K-injectives are homotopy equivalences. -/
@[blueprint "absolute_right_derived_of_k_injective"]
theorem absoluteRightDerivedOfKInjective
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive]
    (hReplace : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (i : K ⟶ I),
      QuasiIso i ∧ CochainComplex.IsKInjective I) :
    let Qc := DerivedCategory.Q (C := C)
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := D)
    let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
    ∃ h : T.HasRightDerivedFunctor W,
      letI := h
      let R := T.totalRightDerived Qc W
      let β := T.totalRightDerivedUnit Qc W
      ∀ G : DerivedCategory D ⥤ B, (R ⋙ G).IsRightDerivedFunctor
        (Functor.whiskerRight β G ≫ (Functor.associator Qc R G).hom) W := by
  intro Qc T W
  let qC := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let qD := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let QhC := DerivedCategory.Qh (C := C)
  let QhD := DerivedCategory.Qh (C := D)
  let eQC : qC ⋙ QhC ≅ Qc := DerivedCategory.quotientCompQhIso C
  let eQD : qD ⋙ QhD ≅ DerivedCategory.Q (C := D) := DerivedCategory.quotientCompQhIso D
  have hObj : ∀ X : DerivedCategory C,
      ∃ (I : CochainComplex C ℤ), I.IsKInjective ∧ Nonempty (QhC.obj (qC.obj I) ≅ X) := by
    intro X
    have : Qc.EssSurj := Localization.essSurj Qc W
    let K₀ := Qc.objPreimage X
    let i₀ : Qc.obj K₀ ≅ X := Qc.objObjPreimageIso X
    obtain ⟨I, i, hi, hKI⟩ := hReplace K₀
    have : IsIso (Qc.map i) := Localization.inverts Qc W i hi
    exact ⟨I, hKI, ⟨eQC.app I ≪≫ (asIso (Qc.map i)).symm ≪≫ i₀⟩⟩
  let Iobj : DerivedCategory C → CochainComplex C ℤ := fun X => (hObj X).choose
  have hKInj : ∀ X, (Iobj X).IsKInjective := fun X => (hObj X).choose_spec.1
  let eObj : ∀ X, QhC.obj (qC.obj (Iobj X)) ≅ X := fun X => (hObj X).choose_spec.2.some
  let homEquivObj : ∀ (K : HomotopyCategory C (ComplexShape.up ℤ)) (X : DerivedCategory C),
      (QhC.obj K ⟶ X) ≃ (K ⟶ qC.obj (Iobj X)) := fun K X =>
    ((Equiv.ofBijective (QhC.map (X := K) (Y := qC.obj (Iobj X)))
        (CochainComplex.IsKInjective.Qh_map_bijective K (Iobj X))).trans
      (Iso.homCongr (Iso.refl _) (eObj X))).symm
  have homEquivObj_symm_apply : ∀ (K : HomotopyCategory C (ComplexShape.up ℤ))
      (X : DerivedCategory C) (g : K ⟶ qC.obj (Iobj X)),
      (homEquivObj K X).symm g = QhC.map g ≫ (eObj X).hom := by
    intro K X g
    simp [homEquivObj]
  have QhC_map_homEquivObj : ∀ (K : HomotopyCategory C (ComplexShape.up ℤ))
      (X : DerivedCategory C) (f : QhC.obj K ⟶ X),
      QhC.map (homEquivObj K X f) ≫ (eObj X).hom = f := by
    intro K X f
    simpa [homEquivObj_symm_apply] using (homEquivObj K X).symm_apply_apply f
  let ρ : DerivedCategory C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
    { obj := fun X => qC.obj (Iobj X)
      map := fun {X Y} u => homEquivObj (qC.obj (Iobj X)) Y ((eObj X).hom ≫ u)
      map_id := fun X => (homEquivObj (qC.obj (Iobj X)) X).symm.injective (by
        simp [homEquivObj_symm_apply, QhC_map_homEquivObj])
      map_comp := fun {X Y Z} u v => (homEquivObj (qC.obj (Iobj X)) Z).symm.injective (by
        simp [homEquivObj_symm_apply, QhC_map_homEquivObj, Functor.map_comp, Category.assoc]
        rw [reassoc_of% QhC_map_homEquivObj, Category.assoc]) }
  let adj : QhC ⊣ ρ := Adjunction.mkOfHomEquiv
    { homEquiv := homEquivObj
      homEquiv_naturality_left_symm := fun f g => by
        simp [homEquivObj_symm_apply, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {K X Y} f g =>
        (homEquivObj K Y).symm.injective (by
          change (homEquivObj K Y).symm (homEquivObj K Y (f ≫ g)) =
            (homEquivObj K Y).symm (homEquivObj K X f ≫ ρ.map g)
          simp [ρ, homEquivObj_symm_apply, QhC_map_homEquivObj, Functor.map_comp,
            Category.assoc]
          rw [← Category.assoc, QhC_map_homEquivObj]) }
  let T' : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory D :=
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QhD
  let eT : T ≅ qC ⋙ T' := NatIso.ofComponents
    (fun K => eQD.symm.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (fun {K L} f => by
      dsimp [T, T', qC, qD, QhD, eQD]
      exact (DerivedCategory.quotientCompQhIso D).inv.naturality
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f))
  let R₀ : DerivedCategory C ⥤ DerivedCategory D := ρ ⋙ T'
  let α₀ : T' ⟶ QhC ⋙ R₀ :=
    Functor.whiskerRight adj.unit T' ≫ (Functor.associator QhC ρ T').hom
  let α₁ : T ⟶ Qc ⋙ R₀ :=
    eT.hom ≫ Functor.whiskerLeft qC α₀ ≫ (Functor.associator qC QhC R₀).inv ≫
      Functor.whiskerRight eQC.hom R₀
  have hα₁_app : ∀ K : CochainComplex C ℤ,
      α₁.app K = eT.hom.app K ≫ T'.map (adj.unit.app (qC.obj K) ≫ ρ.map (eQC.hom.app K)) := by
    intro K
    simp [α₁, α₀, R₀, Functor.map_comp, Category.assoc]
  have hqC_surj : ∀ {K L : CochainComplex C ℤ} (f : qC.obj K ⟶ qC.obj L),
      ∃ g : K ⟶ L, qC.map g = f := by
    intro K L f
    exact ⟨Quot.out f, Quot.out_eq f⟩
  have hR0_lke : R₀.IsLeftKanExtension α₁ := by
    refine ⟨⟨Limits.IsInitial.ofUniqueHom ?_ ?_⟩⟩
    · intro s
      refine StructuredArrow.homMk
        { app := fun X =>
            eT.inv.app (Iobj X) ≫ s.hom.app (Iobj X) ≫
              s.right.map (eQC.inv.app (Iobj X) ≫ adj.counit.app X)
          naturality := fun {X Y} u => by
            obtain ⟨f, hf⟩ := hqC_surj (ρ.map u)
            dsimp [R₀]
            rw [← hf]
            have h1 := eT.inv.naturality f
            dsimp at h1
            rw [Category.assoc, reassoc_of% h1]
            have h2 := s.hom.naturality f
            dsimp at h2
            rw [reassoc_of% h2, Category.assoc, ← s.right.map_comp, ← s.right.map_comp]
            congr 2
            have h3 := eQC.inv.naturality f
            dsimp at h3
            have hc := adj.counit.naturality u
            dsimp at hc
            rw [reassoc_of% h3, hf, hc, Category.assoc] }
        ?_
      ext K
      dsimp
      rw [hα₁_app K]
      obtain ⟨g, hg⟩ := hqC_surj (adj.unit.app (qC.obj K) ≫ ρ.map (eQC.hom.app K))
      rw [← hg]
      have h1 := eT.inv.naturality g
      dsimp at h1
      rw [Category.assoc, reassoc_of% h1, Iso.hom_inv_id_app_assoc]
      have h2 := s.hom.naturality g
      dsimp at h2
      rw [reassoc_of% h2, ← s.right.map_comp]
      have h3 : Qc.map g ≫ eQC.inv.app (Iobj (Qc.obj K)) ≫ adj.counit.app (Qc.obj K) =
          𝟙 (Qc.obj K) := by
        have h3a := eQC.inv.naturality g
        dsimp at h3a
        have hc := adj.counit.naturality (eQC.hom.app K)
        dsimp at hc
        rw [reassoc_of% h3a, hg, QhC.map_comp, Category.assoc, hc,
          adj.left_triangle_components_assoc, Iso.inv_hom_id_app]
      rw [h3, s.right.map_id, Category.comp_id]
    · intro s m
      ext X
      dsimp
      have hm := congr_app m.w (Iobj X)
      dsimp at hm
      rw [← hm, Category.assoc, ← Category.assoc (eT.inv.app (Iobj X)), hα₁_app (Iobj X),
        Iso.inv_hom_id_app_assoc]
      have hnat := m.right.naturality (eQC.inv.app (Iobj X) ≫ adj.counit.app X)
      dsimp [R₀] at hnat ⊢
      rw [← hnat, ← T'.map_comp_assoc, Category.assoc, ← ρ.map_comp,
        Iso.hom_inv_id_app_assoc, adj.right_triangle_components, T'.map_id, Category.id_comp]
  have hR0_rd : R₀.IsRightDerivedFunctor α₁ W := ⟨hR0_lke⟩
  have hHas : T.HasRightDerivedFunctor W :=
    Functor.HasRightDerivedFunctor.mk' (RF := R₀) (α := α₁) (L := Qc)
  refine ⟨hHas, fun G => ?_⟩
  have hR0G_lke : (R₀ ⋙ G).IsLeftKanExtension
      (Functor.whiskerRight α₁ G ≫ (Functor.associator Qc R₀ G).hom) := by
    refine ⟨⟨Limits.IsInitial.ofUniqueHom ?_ ?_⟩⟩
    · intro s
      refine StructuredArrow.homMk
        { app := fun X =>
            G.map (eT.inv.app (Iobj X)) ≫ s.hom.app (Iobj X) ≫
              s.right.map (eQC.inv.app (Iobj X) ≫ adj.counit.app X)
          naturality := fun {X Y} u => by
            obtain ⟨f, hf⟩ := hqC_surj (ρ.map u)
            dsimp [R₀]
            rw [← hf, ← G.map_comp_assoc]
            have h1 := eT.inv.naturality f
            dsimp at h1
            rw [h1, G.map_comp_assoc]
            have h2 := s.hom.naturality f
            dsimp at h2
            rw [reassoc_of% h2, Category.assoc, Category.assoc, ← s.right.map_comp,
              ← s.right.map_comp]
            congr 2
            have h3 := eQC.inv.naturality f
            dsimp at h3
            have hc := adj.counit.naturality u
            dsimp at hc
            rw [reassoc_of% h3, hf, hc, Category.assoc] }
        ?_
      ext K
      dsimp
      rw [Category.comp_id, hα₁_app K]
      obtain ⟨g, hg⟩ := hqC_surj (adj.unit.app (qC.obj K) ≫ ρ.map (eQC.hom.app K))
      rw [← hg, ← G.map_comp_assoc]
      have h1 := eT.inv.naturality g
      dsimp at h1
      rw [Category.assoc, h1, Iso.hom_inv_id_app_assoc]
      have h2 := s.hom.naturality g
      dsimp at h2
      rw [reassoc_of% h2, ← s.right.map_comp]
      have h3 : Qc.map g ≫ eQC.inv.app (Iobj (Qc.obj K)) ≫ adj.counit.app (Qc.obj K) =
          𝟙 (Qc.obj K) := by
        have h3a := eQC.inv.naturality g
        dsimp at h3a
        have hc := adj.counit.naturality (eQC.hom.app K)
        dsimp at hc
        rw [reassoc_of% h3a, hg, QhC.map_comp, Category.assoc, hc,
          adj.left_triangle_components_assoc, Iso.inv_hom_id_app]
      rw [h3, s.right.map_id, Category.comp_id]
    · intro s m
      ext X
      dsimp
      have hm := congr_app m.w (Iobj X)
      dsimp at hm
      rw [Category.comp_id] at hm
      rw [← hm, Category.assoc, ← G.map_comp_assoc, hα₁_app (Iobj X), Iso.inv_hom_id_app_assoc]
      have hnat := m.right.naturality (eQC.inv.app (Iobj X) ≫ adj.counit.app X)
      dsimp [R₀] at hnat ⊢
      rw [← hnat, ← G.map_comp_assoc, ← T'.map_comp, Category.assoc,
        ← ρ.map_comp, Iso.hom_inv_id_app_assoc, adj.right_triangle_components, T'.map_id,
        G.map_id, Category.id_comp]
  have hR0G_rd : (R₀ ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight α₁ G ≫ (Functor.associator Qc R₀ G).hom) W := ⟨hR0G_lke⟩
  let R := T.totalRightDerived Qc W
  let β := T.totalRightDerivedUnit Qc W
  let eR : R₀ ≅ R := Functor.rightDerivedUnique R₀ R α₁ β W
  have hcomm : (Functor.whiskerRight α₁ G ≫ (Functor.associator Qc R₀ G).hom) ≫
      Functor.whiskerLeft Qc (Functor.isoWhiskerRight eR G).hom =
      Functor.whiskerRight β G ≫ (Functor.associator Qc R G).hom := by
    ext K
    dsimp [eR, R, β]
    simp only [Category.comp_id, ← G.map_comp]
    congr 1
    simp [Functor.rightDerivedUnique]
  exact (Functor.isRightDerivedFunctor_iff_of_iso
    (α := Functor.whiskerRight α₁ G ≫ (Functor.associator Qc R₀ G).hom)
    (α' := Functor.whiskerRight β G ≫ (Functor.associator Qc R G).hom)
    W (Functor.isoWhiskerRight eR G) hcomm).1 hR0G_rd

end HodgeAtoms
