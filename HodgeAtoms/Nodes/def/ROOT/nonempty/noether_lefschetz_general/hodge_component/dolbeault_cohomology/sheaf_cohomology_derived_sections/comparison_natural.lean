module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeAtoms

private theorem composeThreeNaturality
    {C : Type u} [Category C]
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : C}
    (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃)
    (cA : A₀ ⟶ A₁) (cB : B₀ ⟶ B₁)
    (bA : A₁ ⟶ A₂) (bB : B₁ ⟶ B₂)
    (dA : A₂ ⟶ A₃) (dB : B₂ ⟶ B₃)
    (hc : f₀ ≫ cB = cA ≫ f₁)
    (hb : f₁ ≫ bB = bA ≫ f₂)
    (hd : f₂ ≫ dB = dA ≫ f₃) :
    ((f₀ ≫ cB) ≫ bB) ≫ dB = ((cA ≫ bA) ≫ dA) ≫ f₃ := by
  calc
    ((f₀ ≫ cB) ≫ bB) ≫ dB = ((cA ≫ f₁) ≫ bB) ≫ dB := by
      exact congrArg (fun k => (k ≫ bB) ≫ dB) hc
    _ = (cA ≫ (f₁ ≫ bB)) ≫ dB := by
      exact congrArg (fun k => k ≫ dB) (Category.assoc cA f₁ bB)
    _ = (cA ≫ (bA ≫ f₂)) ≫ dB := by
      exact congrArg (fun k => (cA ≫ k) ≫ dB) hb
    _ = cA ≫ ((bA ≫ f₂) ≫ dB) := by
      exact Category.assoc cA (bA ≫ f₂) dB
    _ = cA ≫ (bA ≫ (f₂ ≫ dB)) := by
      exact congrArg (fun k => cA ≫ k) (Category.assoc bA f₂ dB)
    _ = cA ≫ (bA ≫ (dA ≫ f₃)) := by
      exact congrArg (fun k => cA ≫ (bA ≫ k)) hd
    _ = (cA ≫ bA) ≫ (dA ≫ f₃) := by
      exact (Category.assoc cA bA (dA ≫ f₃)).symm
    _ = ((cA ≫ bA) ≫ dA) ≫ f₃ := by
      exact (Category.assoc (cA ≫ bA) dA f₃).symm

/-- The objectwise comparisons assemble into a natural isomorphism. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_natural"]
theorem sheafCohomologyComparisonComponents_naturalIso (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (q : ℕ) :
    ∃ e : Sheaf.functorH (Opens.grothendieckTopology X) q ≅
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerived q,
      ∀ F, e.hom.app F = (sheafCohomologyComparisonComponents X q F).hom := by
  classical
  refine ⟨NatIso.ofComponents
    (fun F => sheafCohomologyComparisonComponents X q F) ?_, ?_⟩
  · intro F G f
    let J := Opens.grothendieckTopology X
    let hT : IsTerminal (⊤ : Opens X) := isTerminalTop
    let R : InjectiveResolution F := injectiveResolution F
    let S : InjectiveResolution G := injectiveResolution G
    let g := InjectiveResolution.desc f S R
    let φ : InjectiveResolution.Hom R S f :=
      ⟨g, InjectiveResolution.desc_commutes_zero f S R⟩
    let hmain := mathlib_sheaf_h_derived_sections (J := J) (hT := hT)
    let comp := Classical.choose hmain
    have hnat := (Classical.choose_spec hmain).2.1 F G f R S φ q
    let Γf := Sheaf.Γ J AddCommGrpCat.{u}
    let sections := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens X))
    let γNat : Γf ≅ sections := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} hT
    let eEmb := ComplexShape.embeddingUpNat
    let Hℤ := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (q : ℤ)
    let Hℕ := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) q
    let aR := (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
      R.cochainComplex
    let aS := (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
      S.cochainComplex
    let bR := HomologicalComplex.mapExtendCanonicalIso Γf R.cocomplex eEmb
    let bS := HomologicalComplex.mapExtendCanonicalIso Γf S.cocomplex eEmb
    let cR := HomologicalComplex.extendHomologyIso
      ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex) eEmb
      (j := q) (j' := q) rfl
    let cS := HomologicalComplex.extendHomologyIso
      ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.cocomplex) eEmb
      (j := q) (j' := q) rfl
    let secMap := (sections.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ.hom eEmb)
    let ΓMapℤ := (Γf.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom'
    let ΓMapℕ := (Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom
    let ΓMapℕExt := HomologicalComplex.extendMap ΓMapℕ eEmb
    let bridge (Z : Sheaf J AddCommGrpCat.{u}) (T : InjectiveResolution Z) :=
      Hℤ.mapIso ((NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).app
          T.cochainComplex).symm ≪≫
        Hℤ.mapIso (HomologicalComplex.mapExtendCanonicalIso Γf T.cocomplex eEmb) ≪≫
        HomologicalComplex.extendHomologyIso
          ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj T.cocomplex) eEmb rfl
    have hbridge :
        Hℤ.map ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (HomologicalComplex.extendMap φ.hom eEmb)) ≫ (bridge G S).hom =
          (bridge F R).hom ≫
            (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) q).map
              ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) := by
      have hγ : secMap ≫ aS.inv = aR.inv ≫ ΓMapℤ :=
        (NatIso.mapHomologicalComplex γNat (ComplexShape.up ℤ)).inv.naturality φ.hom'
      have hγH : Hℤ.map secMap ≫ Hℤ.map aS.inv =
          Hℤ.map aR.inv ≫ Hℤ.map ΓMapℤ := by
        exact Eq.trans (Functor.map_comp Hℤ secMap aS.inv).symm
          (Eq.trans (congrArg Hℤ.map hγ) (Functor.map_comp Hℤ aR.inv ΓMapℤ))
      have hb : ΓMapℤ ≫ bS.hom = bR.hom ≫ ΓMapℕExt :=
        HomologicalComplex.mapExtendCanonicalIso_naturality Γf R.cocomplex eEmb φ.hom
      have hbH : Hℤ.map ΓMapℤ ≫ Hℤ.map bS.hom =
          Hℤ.map bR.hom ≫ Hℤ.map ΓMapℕExt := by
        exact Eq.trans (Functor.map_comp Hℤ ΓMapℤ bS.hom).symm
          (Eq.trans (congrArg Hℤ.map hb)
            (Functor.map_comp Hℤ bR.hom ΓMapℕExt))
      have hc : Hℤ.map ΓMapℕExt ≫ cS.hom = cR.hom ≫ Hℕ.map ΓMapℕ := by
        exact HomologicalComplex.extendHomologyIso_hom_naturality ΓMapℕ eEmb rfl
      change Hℤ.map secMap ≫
          ((Hℤ.map aS.inv ≫ Hℤ.map bS.hom) ≫ cS.hom) =
        ((Hℤ.map aR.inv ≫ Hℤ.map bR.hom) ≫ cR.hom) ≫ Hℕ.map ΓMapℕ
      simp only [← Category.assoc, hγH]
      calc
        ((Hℤ.map aR.inv ≫ Hℤ.map ΓMapℤ) ≫ Hℤ.map bS.hom) ≫ cS.hom =
            (Hℤ.map aR.inv ≫ (Hℤ.map ΓMapℤ ≫ Hℤ.map bS.hom)) ≫ cS.hom := by
          exact congrArg (fun k => k ≫ cS.hom)
            (Category.assoc (Hℤ.map aR.inv) (Hℤ.map ΓMapℤ) (Hℤ.map bS.hom))
        _ = (Hℤ.map aR.inv ≫
              (Hℤ.map bR.hom ≫ Hℤ.map ΓMapℕExt)) ≫ cS.hom := by
          exact congrArg (fun k => (Hℤ.map aR.inv ≫ k) ≫ cS.hom) hbH
        _ = Hℤ.map aR.inv ≫
              ((Hℤ.map bR.hom ≫ Hℤ.map ΓMapℕExt) ≫ cS.hom) := by
          exact Category.assoc (Hℤ.map aR.inv)
            (Hℤ.map bR.hom ≫ Hℤ.map ΓMapℕExt) cS.hom
        _ = Hℤ.map aR.inv ≫
              (Hℤ.map bR.hom ≫ (Hℤ.map ΓMapℕExt ≫ cS.hom)) := by
          exact congrArg (fun k => Hℤ.map aR.inv ≫ k)
            (Category.assoc (Hℤ.map bR.hom) (Hℤ.map ΓMapℕExt) cS.hom)
        _ = Hℤ.map aR.inv ≫
              (Hℤ.map bR.hom ≫ (cR.hom ≫ Hℕ.map ΓMapℕ)) := by
          exact congrArg (fun k => Hℤ.map aR.inv ≫ (Hℤ.map bR.hom ≫ k)) hc
        _ = (Hℤ.map aR.inv ≫ Hℤ.map bR.hom) ≫
              (cR.hom ≫ Hℕ.map ΓMapℕ) := by
          exact (Category.assoc (Hℤ.map aR.inv) (Hℤ.map bR.hom)
            (cR.hom ≫ Hℕ.map ΓMapℕ)).symm
        _ = ((Hℤ.map aR.inv ≫ Hℤ.map bR.hom) ≫ cR.hom) ≫
              Hℕ.map ΓMapℕ := by
          exact (Category.assoc (Hℤ.map aR.inv ≫ Hℤ.map bR.hom) cR.hom
            (Hℕ.map ΓMapℕ)).symm
    let hObjF := Sheaf.functorH_obj_coe J q F
    let hObjG := Sheaf.functorH_obj_coe J q G
    let eFExt : (Sheaf.functorH J q).obj F ≃+ Sheaf.H F q := by
      cases hObjF
      exact AddEquiv.refl _
    let eGExt : (Sheaf.functorH J q).obj G ≃+ Sheaf.H G q := by
      cases hObjG
      exact AddEquiv.refl _
    let cF : (Sheaf.functorH J q).obj F ≅
        Hℤ.obj ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          R.cochainComplex) := (eFExt.trans (comp F R q)).toAddCommGrpIso
    let cG : (Sheaf.functorH J q).obj G ≅
        Hℤ.obj ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          S.cochainComplex) := (eGExt.trans (comp G S q)).toAddCommGrpIso
    let eF := cF ≪≫ bridge F R ≪≫ (R.isoRightDerivedObj Γf q).symm
    let eG := cG ≪≫ bridge G S ≪≫ (S.isoRightDerivedObj Γf q).symm
    have hExtNat (x : (Sheaf.functorH J q).obj F) :
        eGExt ((Sheaf.functorH J q).map f x) = Sheaf.H.map f q (eFExt x) := by
      rw [Sheaf.functorH_map]
      cases hObjF
      cases hObjG
      rfl
    have hcmp : (Sheaf.functorH J q).map f ≫ cG.hom = cF.hom ≫ Hℤ.map secMap := by
      apply ConcreteCategory.hom_ext
      intro x
      rw [Sheaf.functorH_map]
      change comp G S q (eGExt ((Sheaf.functorH J q).map f x)) =
        HomologicalComplex.homologyMap
          ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom') (q : ℤ)
          (comp F R q (eFExt x))
      rw [hExtNat]
      exact (hnat (eFExt x)).symm
    have hderived : (R.isoRightDerivedObj Γf q).inv ≫ (Γf.rightDerived q).map f =
        Hℕ.map ΓMapℕ ≫ (S.isoRightDerivedObj Γf q).inv := by
      simpa [Hℕ, ΓMapℕ] using
        (InjectiveResolution.isoRightDerivedObj_inv_naturality f R S φ.hom
          φ.ι_f_zero_comp_hom_f_zero Γf q)
    have hNatIso : (Sheaf.functorH J q).map f ≫ eG.hom =
        eF.hom ≫ (Γf.rightDerived q).map f := by
      let compNat := composeThreeNaturality
        (C := AddCommGrpCat)
        (A₀ := (Sheaf.functorH J q).obj F)
        (A₁ := Hℤ.obj ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          R.cochainComplex))
        (A₂ := Hℕ.obj ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex))
        (A₃ := (Γf.rightDerived q).obj F)
        (B₀ := (Sheaf.functorH J q).obj G)
        (B₁ := Hℤ.obj ((sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          S.cochainComplex))
        (B₂ := Hℕ.obj ((Γf.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.cocomplex))
        (B₃ := (Γf.rightDerived q).obj G)
        ((Sheaf.functorH J q).map f) (Hℤ.map secMap) (Hℕ.map ΓMapℕ)
        ((Γf.rightDerived q).map f) cF.hom cG.hom
        (bridge F R).hom (bridge G S).hom
        (R.isoRightDerivedObj Γf q).inv (S.isoRightDerivedObj Γf q).inv
      have hcomp := compNat hcmp hbridge hderived.symm
      exact hcomp
    have hF : sheafCohomologyComparisonComponents X q F = eF := rfl
    have hG : sheafCohomologyComparisonComponents X q G = eG := rfl
    rw [hG, hF]
    exact hNatIso
  · intro F
    rfl

end HodgeAtoms
