module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_conormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public section
open CategoryTheory Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- The adjoint differential of the smooth projection for a fixed-site
change of rings computes the image of a normalized kernel generator. -/
theorem smoothProjection_ringMap
    {D : Type (u+1)} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B C : Sheaf J CommRingCat.{u+1}} (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    {F : SheafOfModules.{u+1} (ringCatSheaf B) ⥤ SheafOfModules.{u+1} (ringCatSheaf C)}
    [F.Additive] (adj : F ⊣ Sheaf.moduleDirectImage (ringedToposMorphismOfRingMap β))
    {G : SheafOfModules.{u+1} (ringCatSheaf C)} :
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let R := Sheaf.moduleDirectImage (ringedToposMorphismOfRingMap β)
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    ∀ (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      (CochainComplex.singleFunctor _ 0).obj G),
    let p₀ := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
    ∃ (t : Ω ⟶ R.obj G) (f : cotangentKernelInQuotientRing β ⟶ G),
      adj.homEquiv (L.X 0) G p₀ = aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t ∧
      ∀ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)),
        let x := cotangentKernelSectionValue β s
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
        let ξ := e₀.val.app (op V)
          (cotangentSheafGenerator α 0 V (MvPolynomial.X x) -
            cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
        p₀.val.app (op V) ((u₀.hom.app (F.obj (L.X 0))).hom.app (op V)
          ((flatB.map (adj.unit.app (L.X 0))).hom.app (op V) ξ)) =
            (f.val.app (op V)).hom (cotangentKernelSectionClass β s) ∧
        (f.val.app (op V)).hom (cotangentKernelSectionClass β s) =
          (u₀.hom.app G).hom.app (op V) (t.val.app (op V) ((sheafDifferentialPair α).2.d x)) := by
  intro L Ω aug flatB R flatC u₀ p p₀
  obtain ⟨m, hm⟩ := moduleDirectImage_sectionIso_restrict β (ringedToposMorphismOfRingMap β)
    (Iso.refl _) (ringMap_adjMap_app β) G
  have h : ∀ V (x : (R.obj G).val.obj V), (m.val.app V).hom x = (u₀.hom.app G).hom.app V x :=
    fun V x => (hm V x).trans rfl
  with_reducible exact smoothProjection_conormal α β adj (G := G) u₀ ⟨m, h⟩ p

/-- The two presentations of the identity direct image induce the
same evaluation after any module homomorphism. -/
theorem ringMap_section_comparison
    {D : Type (u+1)} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {B C : Sheaf J CommRingCat.{u+1}} (β : B ⟶ C)
    {M N : SheafOfModules.{u+1} (ringCatSheaf C)} (q : M ⟶ N) (V : D) :
    let g := ringedToposMorphismOfRingMap β
    let R := Sheaf.moduleDirectImage g
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let u₀ : R ⋙ flatB ≅ flatC := eqToIso (by rfl)
    let v := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
    ∀ x : (R.obj M).val.obj (op V),
      q.val.app (op V) ((v.hom.app M).hom.app (op V) x) =
      q.val.app (op V) ((u₀.hom.app M).hom.app (op V) x) := by
  intro g R flatB flatC u₀ v x
  rfl

/-- A derived smooth identification determines a cochain projection
and an ordinary conormal differential. Identifying that differential
with the given one suffices for the normalized comparison. -/
theorem exists_conormalComparison_of_projection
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
    ∀ e : DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj G,
    ∃ (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (t : Ω ⟶ R.obj G) (f : cotangentKernelInQuotientRing β ⟶ G),
      DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app G = e.hom ∧
      adj.homEquiv (L.X 0) G (p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) =
        aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t ∧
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
  intro R adj X flatB flatC u₀ e
  have hx : CochainComplex.IsStrictlyLE X 0 := (CochainComplex.isStrictlyLE_iff X 0).mpr
    (fun n hn => F.map_isZero (cotangentComplex_positive α n hn))
  obtain ⟨p, hp, hq⟩ := exists_smoothCochainProjection e
  with_reducible have hw' := smoothProjection_ringMap α β (F := F) adj (G := G) p
  obtain ⟨t, f, ht, hf⟩ := hw'
  with_reducible refine ⟨p, t, f, hq, ht, fun V s => (hf V s).2, ?_⟩
  intro M d i b hb he
  subst f
  with_reducible refine exists_ringedConormalCochainComparison α β d i p hp hb ?_
  intro V s
  have hv := (hf V s).1
  unfold cotangentKernelSectionValue cotangentKernelSectionClass at hv
  change _ = ((i.hom ≫ d).val.app (op V)).hom _
  dsimp only [Functor.mapHomologicalComplex]
  let q : F.obj (L.X 0) ⟶ G := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
  refine (ringMap_section_comparison β q V _).trans ?_
  with_reducible exact hv
end HodgeAtoms.Stack
