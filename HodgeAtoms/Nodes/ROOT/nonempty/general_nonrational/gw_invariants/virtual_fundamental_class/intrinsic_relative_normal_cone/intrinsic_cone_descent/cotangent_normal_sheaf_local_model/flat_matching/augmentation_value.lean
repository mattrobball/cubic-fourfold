module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projected.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_augmentation
public section
open CategoryTheory Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- Smooth projection on the polynomial model is normalized by the
derived augmentation of the ambient cotangent complex. -/
theorem exists_conormalComparison_of_augmentation
    {D : Type (u+1)} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B C : Sheaf J CommRingCat.{u+1}} (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf C))]
    {G : SheafOfModules.{u+1} (ringCatSheaf C)} :
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let R := Sheaf.moduleDirectImage g
    let adj := Sheaf.modulePullbackDirectImageAdjunction B C g
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    let Dg := Sheaf.ringedToposTotalLeftPullback B C g
    let κ := Sheaf.ringedToposPullbackCochainComparison B C g
    ∀ e : DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj G,
    ∃ (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (t : Ω ⟶ R.obj G) (f : cotangentKernelInQuotientRing β ⟶ G),
      DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app G = e.hom ∧
      Dg.map (DerivedCategory.Q.map aug) ≫ derivedSingleCochainComparison F Dg κ 0 Ω ≫
          (DerivedCategory.singleFunctor _ 0).map ((adj.homEquiv Ω G).symm t) =
        κ.app L ≫ e.hom ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app G ∧
      (∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
        (f.val.app (op V)).hom (cotangentKernelSectionClass β s) =
          (u₀.hom.app G).hom.app (op V) (t.val.app (op V)
            ((sheafDifferentialPair α).2.d (cotangentKernelSectionValue β s)))) ∧
      ∀ {M : SheafOfModules.{u+1} (ringCatSheaf C)} (d : M ⟶ G)
        (i : cotangentKernelInQuotientRing β ≅ M)
        {b : (DerivedCategory.TStructure.t.truncGE (-1)).obj
            (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β)) ≅
          ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧},
        isCotangentConormalTruncation β b → f = i.hom ≫ d →
          ∃ c, isRingedConormalCochainComparison α β d i p c := by
  intro L Ω aug g F
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro R adj X flatB flatC u₀ Dg κ e
  with_reducible have h := exists_conormalComparison_of_projection α β (G := G) e
  obtain ⟨p, t, f, hp, ht, hf, hc⟩ := h
  with_reducible refine ⟨p, t, f, hp, ?_, hf, hc⟩
  with_reducible have he := smoothProjection_augmentation adj Dg κ aug p t ht
  have hq : e.hom ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app G = DerivedCategory.Q.map p := by
    rw [← hp, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [hq]
  exact he
end HodgeAtoms.Stack
