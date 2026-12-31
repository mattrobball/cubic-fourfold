module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeAtoms.SheafSingular

set_option backward.isDefEq.respectTransparency false in
/-- Pullback commutes with the first three stages (raw to sheaf, and extension by zero
to integer degrees along the canonical embedding). -/
@[blueprint "ext_pullback_low_naturality"]
theorem ext_pullback_low_naturality {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z') (k : ℕ)
    (a : Cohomology ℤ Z' k) :
    let P2 : globalSingularCochainSheafComplex ℤ Z' ⟶
        globalSingularCochainSheafComplex ℤ Y' :=
      globalSingularSheafRestriction ℤ g
    let lowClass (W : TopCat.{0}) (x : Cohomology ℤ W k) :
        ((globalSingularCochainSheafComplex ℤ W).extend
          ComplexShape.embeddingUpNat).homology (k : ℤ) :=
      let e₁ := ordinarySingularCohomologyEquivGlobalRaw ℤ W k
      let e₂ := (HomologicalComplex.homologyMap
        (topOpenToGlobalSingularCochainSheafComplex ℤ W) k).hom
      let e₃ := ((globalSingularCochainSheafComplex ℤ W).extendHomologyIso
        ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
      e₃ (e₂ (e₁ x))
    (HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ)).hom
        (lowClass Z' a) = lowClass Y' (cohomologyMap ℤ k g a) := by
  intro P2 lowClass
  have hP2 : P2 = globalSingularSheafRestriction ℤ g := rfl
  set IsoZ := (globalSingularCochainSheafComplex ℤ Z').extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl with hIsoZ
  set IsoY := (globalSingularCochainSheafComplex ℤ Y').extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl with hIsoY
  set topZ := topOpenToGlobalSingularCochainSheafComplex ℤ Z' with htopZ
  set topY := topOpenToGlobalSingularCochainSheafComplex ℤ Y' with htopY
  set gr := globalRawSingularRestriction ℤ g with hgr
  set e1Z := ordinarySingularCohomologyEquivGlobalRaw ℤ Z' k with he1Z
  set e1Y := ordinarySingularCohomologyEquivGlobalRaw ℤ Y' k with he1Y
  have hLowZ : lowClass Z' a =
      IsoZ.symm.addCommGroupIsoToAddEquiv
        ((HomologicalComplex.homologyMap topZ k).hom (e1Z a)) := rfl
  have hLowY : lowClass Y' (cohomologyMap ℤ k g a) =
      IsoY.symm.addCommGroupIsoToAddEquiv
        ((HomologicalComplex.homologyMap topY k).hom
          (e1Y (cohomologyMap ℤ k g a))) := rfl
  have hExt : ∀ (y : (globalSingularCochainSheafComplex ℤ Z').homology k),
      (HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ)).hom
          (IsoZ.symm.addCommGroupIsoToAddEquiv y) =
        IsoY.symm.addCommGroupIsoToAddEquiv
          ((HomologicalComplex.homologyMap P2 k).hom y) := by
    intro y
    have hNat := HomologicalComplex.extendHomologyIso_hom_naturality P2
      ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl
    rw [← hIsoZ, ← hIsoY] at hNat
    have hExtCat : IsoZ.inv ≫ (HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ)) =
        (HomologicalComplex.homologyMap P2 k) ≫ IsoY.inv := by
      calc IsoZ.inv ≫ (HomologicalComplex.homologyMap
              (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ))
          = IsoZ.inv ≫ (HomologicalComplex.homologyMap
              (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ))
              ≫ IsoY.hom ≫ IsoY.inv := by
            rw [Iso.hom_inv_id, Category.comp_id]
        _ = (IsoZ.inv ≫ (HomologicalComplex.homologyMap
              (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) (k : ℤ))
              ≫ IsoY.hom) ≫ IsoY.inv := by
            simp only [Category.assoc]
        _ = (IsoZ.inv ≫ (IsoZ.hom ≫
              (HomologicalComplex.homologyMap P2 k))) ≫ IsoY.inv := by
            rw [hNat]
        _ = ((IsoZ.inv ≫ IsoZ.hom) ≫
              (HomologicalComplex.homologyMap P2 k)) ≫ IsoY.inv := by
            simp only [Category.assoc]
        _ = (HomologicalComplex.homologyMap P2 k) ≫ IsoY.inv := by
            rw [Iso.inv_hom_id, Category.id_comp]
    have hcomp := congrArg (fun f => AddCommGrpCat.Hom.hom f y) hExtCat
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hcomp
    simp only [← Iso.symm_hom, ← Iso.addCommGroupIsoToAddEquiv_apply] at hcomp
    exact hcomp
  have hSheaf : (HomologicalComplex.homologyMap P2 k).hom
        ((HomologicalComplex.homologyMap topZ k).hom (e1Z a)) =
      (HomologicalComplex.homologyMap topY k).hom
        ((HomologicalComplex.homologyMap gr k).hom (e1Z a)) := by
    have hEqTop : globalRawPushforwardToSingularSheaf ℤ g =
        topOpenToGlobalSingularCochainSheafComplex ℤ Y' := by
      apply HomologicalComplex.Hom.ext
      funext m
      rw [topOpenToGlobalSingularCochainSheafComplex_f]
      rfl
    have hNatSheaf : topZ ≫ P2 = gr ≫ topY := by
      have h := globalSingularSheafRestriction_naturality ℤ g
      rw [hEqTop] at h
      rw [← htopZ, ← hP2, ← hgr, ← htopY] at h
      exact h
    have hSheafCat : (HomologicalComplex.homologyMap topZ k) ≫
        (HomologicalComplex.homologyMap P2 k) =
        (HomologicalComplex.homologyMap gr k) ≫
          (HomologicalComplex.homologyMap topY k) := by
      calc (HomologicalComplex.homologyMap topZ k) ≫
            (HomologicalComplex.homologyMap P2 k) =
          HomologicalComplex.homologyMap (topZ ≫ P2) k :=
            (HomologicalComplex.homologyMap_comp topZ P2 k).symm
        _ = HomologicalComplex.homologyMap (gr ≫ topY) k := by
            rw [hNatSheaf]
        _ = (HomologicalComplex.homologyMap gr k) ≫
              (HomologicalComplex.homologyMap topY k) :=
            HomologicalComplex.homologyMap_comp gr topY k
    have hcomp := congrArg
      (fun f => AddCommGrpCat.Hom.hom f (e1Z a)) hSheafCat
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hcomp
    exact hcomp
  have hOrd : (HomologicalComplex.homologyMap gr k).hom (e1Z a) =
      e1Y (cohomologyMap ℤ k g a) := by
    have hTopPre : (topOpenSingularChainComplexIso ℤ Y').inv ≫
        preimageOpenChainMap ℤ g (⊤ : Opens Z') ≫
          (topOpenSingularChainComplexIso ℤ Z').hom =
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map g := by
      let F := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
        (ModuleCat.of ℤ ℤ))
      change F.map (Opens.inclusionTopIso Y').inv ≫
          F.map (preimageOpenToOpen g (⊤ : Opens Z')) ≫
            F.map (Opens.inclusionTopIso Z').hom = F.map g
      rw [← F.map_comp, ← F.map_comp]
      congr 1
    have hChain : (topOpenSingularChainComplexIso ℤ Y').inv ≫
        preimageOpenChainMap ℤ g (⊤ : Opens Z') =
        ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
          (ModuleCat.of ℤ ℤ)).map g ≫
          (topOpenSingularChainComplexIso ℤ Z').inv :=
      Iso.eq_comp_inv (topOpenSingularChainComplexIso ℤ Z') |>.mpr hTopPre
    set IsoSZ := globalRawSingularCochainComplexIso ℤ Z' ≪≫
      ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).mapIso
          (singularCochainComplexIsoTopOpen ℤ Z').symm with hIsoSZ
    set IsoSY := globalRawSingularCochainComplexIso ℤ Y' ≪≫
      ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).mapIso
          (singularCochainComplexIsoTopOpen ℤ Y').symm with hIsoSY
    have hTrans : gr ≫ IsoSY.hom =
        IsoSZ.hom ≫ ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
            (HomologicalComplex.linearDualMap
              (singularChainComplexMap ℤ g)) := by
      apply HomologicalComplex.Hom.ext
      funext n
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro φ
      change OpenCochains ℤ Z' (.op (⊤ : Opens Z')) n at φ
      apply LinearMap.ext
      intro c
      exact congrArg φ (ConcreteCategory.congr_hom
        (congrArg (fun f ↦ f.f n) hChain) c)
    have hHomTrans : (HomologicalComplex.homologyMap gr k) ≫
        (HomologicalComplex.homologyMap IsoSY.hom k) =
        (HomologicalComplex.homologyMap IsoSZ.hom k) ≫
          (HomologicalComplex.homologyMap
            (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
              (ComplexShape.up ℕ)).map
                (HomologicalComplex.linearDualMap
                  (singularChainComplexMap ℤ g))) k) := by
      have h := congrArg (fun φ => HomologicalComplex.homologyMap φ k) hTrans
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
      exact h
    set DSZ := CategoryTheory.ShortComplex.mapHomologyIso
      (((SingularCochainComplex ℤ Z').sc k))
      (forget₂ (ModuleCat ℤ) AddCommGrpCat) with hDSZ
    set DSY := CategoryTheory.ShortComplex.mapHomologyIso
      (((SingularCochainComplex ℤ Y').sc k))
      (forget₂ (ModuleCat ℤ) AddCommGrpCat) with hDSY
    have hHomTransIso : (HomologicalComplex.homologyMap gr k) ≫
        (HomologicalComplex.homologyMapIso IsoSY k).hom =
        (HomologicalComplex.homologyMapIso IsoSZ k).hom ≫
          (HomologicalComplex.homologyMap
            (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
              (ComplexShape.up ℕ)).map
                (HomologicalComplex.linearDualMap
                  (singularChainComplexMap ℤ g))) k) := by
      rw [HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom]
      exact hHomTrans
    have hTransSymm : (HomologicalComplex.homologyMapIso IsoSZ k).inv ≫
        (HomologicalComplex.homologyMap gr k) =
        (HomologicalComplex.homologyMap
          (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.up ℕ)).map
              (HomologicalComplex.linearDualMap
                (singularChainComplexMap ℤ g))) k) ≫
          (HomologicalComplex.homologyMapIso IsoSY k).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hHomTransIso,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hDnat : DSZ.inv ≫ (HomologicalComplex.homologyMap
          (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.up ℕ)).map
              (HomologicalComplex.linearDualMap
                (singularChainComplexMap ℤ g))) k) =
        ((forget₂ (ModuleCat ℤ) AddCommGrpCat).map
          (HomologicalComplex.homologyMap
            (HomologicalComplex.linearDualMap
              (singularChainComplexMap ℤ g)) k)) ≫ DSY.inv :=
      (CategoryTheory.ShortComplex.mapHomologyIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
          (ComplexShape.up ℕ) k).map
            (HomologicalComplex.linearDualMap
              (singularChainComplexMap ℤ g)))
        (forget₂ (ModuleCat ℤ) AddCommGrpCat)).symm
    have hHomIsoTrans : ∀ {K L M : HomologicalComplex AddCommGrpCat.{0}
          (ComplexShape.up ℕ)} (i1 : K ≅ L) (i2 : L ≅ M),
        HomologicalComplex.homologyMapIso (i1 ≪≫ i2) k =
          (HomologicalComplex.homologyMapIso i1 k) ≪≫
            (HomologicalComplex.homologyMapIso i2 k) := by
      intros K L M i1 i2
      apply Iso.ext
      simp [HomologicalComplex.homologyMapIso_hom,
        HomologicalComplex.homologyMap_comp]
    have hHomIsoSymm : ∀ {K L : HomologicalComplex AddCommGrpCat.{0}
          (ComplexShape.up ℕ)} (i : K ≅ L),
        HomologicalComplex.homologyMapIso i.symm k =
          (HomologicalComplex.homologyMapIso i k).symm := by
      intros K L i
      apply Iso.ext
      simp [HomologicalComplex.homologyMapIso_hom,
        HomologicalComplex.homologyMapIso_inv]
    have hHF : ∀ {K L : HomologicalComplex (ModuleCat ℤ) (ComplexShape.up ℕ)}
        (φ : K ≅ L),
        HomologicalComplex.homologyMapIso
          (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.up ℕ)).mapIso φ) k =
          (CategoryTheory.ShortComplex.mapHomologyIso (K.sc k)
            (forget₂ (ModuleCat ℤ) AddCommGrpCat)) ≪≫
            ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
              (HomologicalComplex.homologyMapIso φ k)) ≪≫
              (CategoryTheory.ShortComplex.mapHomologyIso (L.sc k)
                (forget₂ (ModuleCat ℤ) AddCommGrpCat)).symm := by
      intros K L φ
      apply Iso.ext
      simp only [HomologicalComplex.homologyMapIso_hom, Functor.mapIso_hom,
        CategoryTheory.Iso.trans_hom]
      rw [← Category.assoc]
      apply Iso.eq_comp_inv
        (CategoryTheory.ShortComplex.mapHomologyIso (L.sc k)
          (forget₂ (ModuleCat ℤ) AddCommGrpCat)) |>.mpr
      change CategoryTheory.ShortComplex.homologyMap
            (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapShortComplex).map
                ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
                  (ComplexShape.up ℕ) k).map φ.hom)) ≫
          (CategoryTheory.ShortComplex.mapHomologyIso (L.sc k)
            (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom =
        ((CategoryTheory.ShortComplex.mapHomologyIso (K.sc k)
            (forget₂ (ModuleCat ℤ) AddCommGrpCat)).hom) ≫
          ((forget₂ (ModuleCat ℤ) AddCommGrpCat).map
            (CategoryTheory.ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
                (ComplexShape.up ℕ) k).map φ.hom)))
      exact CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
          (ComplexShape.up ℕ) k).map φ.hom)
        (forget₂ (ModuleCat ℤ) AddCommGrpCat)
    have hMapIsoSymm : ∀ {K L : HomologicalComplex (ModuleCat ℤ)
          (ComplexShape.up ℕ)} (i : K ≅ L),
        (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
          (ComplexShape.up ℕ)).mapIso i).symm =
          ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.up ℕ)).mapIso i.symm := by
      intros K L i
      apply Iso.ext
      simp
    have hJiso : ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
          (HomologicalComplex.homologyMapIso
            (singularCochainComplexIsoTopOpen ℤ Z') k)) ≪≫
          (topOpenForgottenSingularCochainHomologyIso ℤ Z' k).symm ≪≫
            (HomologicalComplex.homologyMapIso
              (globalRawSingularCochainComplexIso ℤ Z') k).symm =
        DSZ.symm ≪≫ (HomologicalComplex.homologyMapIso IsoSZ k).symm := by
      rw [← hHomIsoSymm (IsoSZ), hIsoSZ, CategoryTheory.Iso.trans_symm,
        hMapIsoSymm, CategoryTheory.Iso.symm_symm_eq, hHomIsoTrans,
        hHF (singularCochainComplexIsoTopOpen ℤ Z'),
        hHomIsoSymm (globalRawSingularCochainComplexIso ℤ Z')]
      simp [CategoryTheory.Iso.trans_assoc, CategoryTheory.Iso.symm_self_id,
        CategoryTheory.Iso.refl_trans, CategoryTheory.Iso.trans_refl,
        hDSZ, topOpenForgottenSingularCochainHomologyIso]
    have hJisoY : ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
          (HomologicalComplex.homologyMapIso
            (singularCochainComplexIsoTopOpen ℤ Y') k)) ≪≫
          (topOpenForgottenSingularCochainHomologyIso ℤ Y' k).symm ≪≫
            (HomologicalComplex.homologyMapIso
              (globalRawSingularCochainComplexIso ℤ Y') k).symm =
        DSY.symm ≪≫ (HomologicalComplex.homologyMapIso IsoSY k).symm := by
      rw [← hHomIsoSymm (IsoSY), hIsoSY, CategoryTheory.Iso.trans_symm,
        hMapIsoSymm, CategoryTheory.Iso.symm_symm_eq, hHomIsoTrans,
        hHF (singularCochainComplexIsoTopOpen ℤ Y'),
        hHomIsoSymm (globalRawSingularCochainComplexIso ℤ Y')]
      simp [CategoryTheory.Iso.trans_assoc, CategoryTheory.Iso.symm_self_id,
        CategoryTheory.Iso.refl_trans, CategoryTheory.Iso.trans_refl,
        hDSY, topOpenForgottenSingularCochainHomologyIso]
    have hTransAdd : ∀ {X Y Z : AddCommGrpCat} (i1 : X ≅ Y) (i2 : Y ≅ Z),
        (i1 ≪≫ i2).addCommGroupIsoToAddEquiv =
          i1.addCommGroupIsoToAddEquiv.trans i2.addCommGroupIsoToAddEquiv := by
      intros
      rfl
    have hE1Z : e1Z = DSZ.symm.addCommGroupIsoToAddEquiv.trans
        ((HomologicalComplex.homologyMapIso IsoSZ k).symm.addCommGroupIsoToAddEquiv) := by
      have h1 : e1Z = (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
            (HomologicalComplex.homologyMapIso
              (singularCochainComplexIsoTopOpen ℤ Z') k)) ≪≫
            (topOpenForgottenSingularCochainHomologyIso ℤ Z' k).symm ≪≫
              (HomologicalComplex.homologyMapIso
                (globalRawSingularCochainComplexIso ℤ Z') k).symm).addCommGroupIsoToAddEquiv :=
        rfl
      rw [h1, hJiso, hTransAdd]
    have hE1Y : e1Y = DSY.symm.addCommGroupIsoToAddEquiv.trans
        ((HomologicalComplex.homologyMapIso IsoSY k).symm.addCommGroupIsoToAddEquiv) := by
      have h1 : e1Y = (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
            (HomologicalComplex.homologyMapIso
              (singularCochainComplexIsoTopOpen ℤ Y') k)) ≪≫
            (topOpenForgottenSingularCochainHomologyIso ℤ Y' k).symm ≪≫
              (HomologicalComplex.homologyMapIso
                (globalRawSingularCochainComplexIso ℤ Y') k).symm).addCommGroupIsoToAddEquiv :=
        rfl
      rw [h1, hJisoY, hTransAdd]
    have hOrdFinal : (HomologicalComplex.homologyMap gr k).hom (e1Z a) =
        e1Y (cohomologyMap ℤ k g a) := by
      rw [hE1Z, hE1Y]
      show (HomologicalComplex.homologyMap gr k).hom
            ((AddCommGrpCat.Hom.hom (HomologicalComplex.homologyMapIso IsoSZ k).inv)
              (AddCommGrpCat.Hom.hom DSZ.inv a)) =
          (AddCommGrpCat.Hom.hom (HomologicalComplex.homologyMapIso IsoSY k).inv)
            (AddCommGrpCat.Hom.hom DSY.inv (cohomologyMap ℤ k g a))
      have h1 := congrArg
        (fun f => AddCommGrpCat.Hom.hom f
          (AddCommGrpCat.Hom.hom DSZ.inv a)) hTransSymm
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h1
      have h2 := congrArg
        (fun f => AddCommGrpCat.Hom.hom f a) hDnat
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h2
      rw [h2] at h1
      exact h1
    exact hOrdFinal
  rw [hLowZ, hLowY]
  rw [hExt]
  exact congrArg _ (hSheaf.trans (congrArg _ hOrd))

end HodgeAtoms.SheafSingular
