module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.factor_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_squares.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.identity_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.post_ambient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.post_quotient.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_resolution.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

open HomologicalComplex
open DerivedCategory (Q)
/-- After changing the base ring, the normalized comparison respects
the ambient cotangent map and the map to the relative complex. -/
theorem chartFactor_composite
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p : RingedToposMorphism R S) (φ : A ⟶ R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage p.geometric).obj R)))] :
    let B := (ringedInverseImage p.geometric).obj R
    let f : RingedToposMorphism R B := ⟨p.geometric, 𝟙 B⟩
    let g := ringedToposMorphismOfRingMap p.structureMap
    let e := ringedToposFactorizationIso p
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ p).choose_spec.2
    let α := (ringedInverseImage p.geometric).map φ
    let L := DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)
    let β := p.structureMap
    let E := SheafOfModules.{w} (ringCatSheaf S)
    let X := ((modulePullback B S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (cotangentCochainComplexOfSheafMap α)
    let U := cotangentCochainComplexOfSheafMap β
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ {A' : Sheaf K CommRingCat.{w}} (s : A' ⟶ S) (a : (ringedInverseImage p.geometric).obj A ⟶ A')
      (ha : α ≫ β = a ≫ s) [IsIso (ringedCotangentBaseRingMap (α ≫ β) s a ha)]
      (z : A' ⟶ B) (hz : z ≫ β = s), a ≫ z = α →
    ∀ {M G : E} (d : M ⟶ G) (kM : cotangentKernelInQuotientRing β ≅ M),
    let V := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
    ∀ (p₀ : X ⟶ (CochainComplex.singleFunctor E 0).obj G)
      (c : Q.obj (cotangentCochainComplexOfSheafMap s) ⟶ Q.obj V)
      (e₀ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (Q.obj U) ≅
        ((DerivedCategory.singleFunctor E 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧)
      (ι : (CochainComplex.singleFunctor E 0).obj G ⟶ V)
      (π : V ⟶ (CochainComplex.singleFunctor E (-1)).obj M),
      isRingedConormalCochainComparison α β d kM p₀ (ringedCotangentBaseRingMap (α ≫ β) s a ha ≫ c) →
      isCotangentConormalTruncation β e₀ →
      ι.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (doubleXIso₁ d h (by decide)).inv →
      π.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      ringedToposCotangentMap φ s p a ha ≫ c =
      (totalPullbackTwoMorphismComparison e).inv.app L ≫
      (totalPullbackCompositionComparison f g).hom.app L ≫
      (ringedToposTotalLeftPullback B S g).map
        (ringedToposCotangentMap φ α f (𝟙 _) (by change α ≫ 𝟙 _ = 𝟙 _ ≫ α; rw [Category.comp_id, Category.id_comp])) ≫
      (ringedToposPullbackCochainComparison B S g).app (cotangentCochainComplexOfSheafMap α) ≫
        Q.map p₀ ≫ Q.map ι ∧
      c ≫ Q.map π = cotangentIdentityChange s β z hz ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj U) ≫ e₀.hom ≫
          ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing β) ≫ (DerivedCategory.singleFunctor E (-1)).map kM.hom := by
  intro B f g e α L β E X U h A' s a ha hi z hz he M G d kM V p₀ c e₀ ι π hc hc₀ hι hπ
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  obtain ⟨hu, r, j, hr, hj⟩ := ringedComparison_squares α β d kM p₀ _ e₀ ι π hc hc₀ hι hπ
  constructor
  · have hα : α ≫ β = 𝟙 _ ≫ (α ≫ β) := (Category.id_comp _).symm
    rw [← chartFactor_post p φ s a ha hα, chartFactor_cotangent p φ hα]
    have reass {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : DerivedCategory.{w} E}
        (a₀ : A₀ ⟶ A₁) (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄)
        (a₄ : A₄ ⟶ A₅) (a₅ : A₅ ⟶ A₆) (a₆ : A₆ ⟶ A₇)
        (y : A₄ ⟶ A₇) (hy : a₄ ≫ a₅ ≫ a₆ = y) :
        ((a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ a₅) ≫ a₆ = a₀ ≫ a₁ ≫ a₂ ≫ a₃ ≫ y := by
      simp only [Category.assoc, hy]
    exact reass _ _ _ _ _ _ _ _ hu
  · have hq := chartQuotient_post α β s a ha z hz he r j hr
    have hm := towerMiddleCochainMap_quasiIso_of_resolution α β j
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hm
    apply (cancel_epi (ringedCotangentBaseRingMap (α ≫ β) s a ha)).mp
    apply (cancel_epi (Q.map (towerMiddleCochainMap α β j))).mp
    simp only [Category.assoc] at hj
    rw [hj, reassoc_of% hq]

end HodgeAtoms.Stack
