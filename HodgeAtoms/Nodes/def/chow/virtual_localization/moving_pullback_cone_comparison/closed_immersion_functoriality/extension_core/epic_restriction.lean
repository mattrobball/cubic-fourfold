module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.free_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.compatible_refinement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.trunc_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.epi_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_epicNear
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₀ : ℕ}
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (C : RelativeConeEmbeddingChart p.left) (y : C.U) [IsAffine C.U] [IsAffine C.P]
    [AlgebraicGeometry.IsIntegral C.P] (s : C.P ⟶ Spec (.of K))
    (hs : C.toTarget.vcomp S.toBase = schemeStackMap s)
    (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  (
    let R := structureSheafCommRing X.X.toSchPseudofunctor
  let hU : IsDeligneMumford (schemeStack C.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C.U)
  let hP : IsDeligneMumford (schemeStack C.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C.P)
  let RU := structureSheafCommRing (schemeStack C.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism C.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack C.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback C.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack C.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} C.U.ringCatSheaf.obj ((Scheme.Modules.pullback C.i).obj C.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf C.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap C.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd C.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap C.i)
        C.toSource C.toTarget C.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    ∃ U : C.U.Opens, y ∈ U ∧
      ∀ {V : Scheme.{0}} (f : V ⟶ C.U) [IsAffine V] [Etale f], Set.range f ⊆ U →
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      Epi ((Sheaf.modulePullback RU (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hU hV)).map γ)) →
    ∃ (W : RelativeConeEmbeddingChart p.left) (x : W.U),
      (∃ t : W.point ⟶ C.point, Etale t.base ∧ t.base x = y) ∧
      StackPoints.ofScheme W.toSource x = StackPoints.ofScheme C.toSource y ∧ IsAffine W.U ∧ IsAffine W.P ∧
      AlgebraicGeometry.IsIntegral W.P ∧ (∃ (s : W.P ⟶ Spec (.of K)),
        W.toTarget.vcomp S.toBase = schemeStackMap s ∧
        SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) ∧
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    (∃ (m : ℕ)
        (ι : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin m → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _) ∧
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    Epi γ := by
  intro P h
  obtain ⟨M,r,I,j,γ,hend,hγ,U,hy,he⟩ := h
  have := SmoothOfRelativeDimension.smooth (b + (r₀ : ℤ)).toNat s
  obtain ⟨Good,loc,prop⟩ := coneSpecialization_ambientRestriction (p := p) C y s U hy
  obtain ⟨S₀,hS₀,hfree⟩ := exists_double_finiteFree P.neg_locallyFree P.zero_locallyFree
    (normalSheafChartEtaleObject C).object
  obtain ⟨W,θ,sq,f,het,⟨x,hx⟩,heq,_,hf,hU,hP,hgood⟩ :=
    regularSpecialization_chosenSquare hX.1 C y Good loc hS₀
  have hθ := hx
  have hθet := het
  rw [heq] at hx het
  obtain ⟨hr,hi,hinc⟩ := prop W.P sq.r hgood
  obtain ⟨hp,hs',hd'⟩ := coneSpecialization_refinedDimension (p := p) sq x s hs _ hd
  rw [hx] at hp
  refine ⟨W,x,⟨θ,hθet,hθ⟩,hp,hU,hP,hi,⟨_,hs',hd'⟩,exists_etaleFrameSplitting (X := X.X)
    (𝟙 _) P.zero (hfree f hf).2,?_⟩
  have hem := he sq.h (by
    rintro _ ⟨z,rfl⟩
    exact hinc _ ⟨W.i z, congrArg (fun a : W.U ⟶ C.P => a z) sq.isPullback.w⟩)
  let hu := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C.U)
  let hv := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let g := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hu hv
  obtain ⟨M',r',I',j',hend'⟩ := exists_embeddingConormalEnd W
  obtain ⟨a,e,d,hi',ha,hδ⟩ := coneSpecialization_compatibleRefinement hX.1 hS.1 E.presentation sq I I'
  obtain ⟨k,hk,hk'⟩ := coneSpecialization_truncIso g j j' d
  let R := structureSheafCommRing X.X.toSchPseudofunctor
  let RU := structureSheafCommRing (schemeStack C.U).toSchPseudofunctor
  let RV := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let f₁ := inducedEtaleRingedToposMorphism C.toSource hX.1 hu
  let f₂ := inducedEtaleRingedToposMorphism W.toSource hX.1 hv
  let : (Sheaf.modulePullback R RU f₁).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU f₁).choose
  let : (Sheaf.modulePullback R RV f₂).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV f₂).choose
  let : (Sheaf.modulePullback RU RV g).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV g).choose
  let Y := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)
  obtain ⟨γ',he',hγ'⟩ := coneSpecialization_epiDescent
    (α := Sheaf.ringedToposPullbackCochainComparison R RU f₁)
    (β := Sheaf.ringedToposPullbackCochainComparison RU RV g)
    (η := Sheaf.ringedToposPullbackCochainComparison R RV f₂)
    a e (ha Y) (P.iso.hom ≫ E.morphism) _ _ d (conormalTruncationMap j)
    (conormalTruncationMap j') k hδ hk'
    (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) γ hγ hem
  exact ⟨M',r',I',j',γ',hend',hγ',he'⟩

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_epicRestriction
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₀ : ℕ}
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (C : RelativeConeEmbeddingChart p.left) (y : C.U) [IsAffine C.U] [IsAffine C.P]
    [AlgebraicGeometry.IsIntegral C.P] (s : C.P ⟶ Spec (.of K))
    (hs : C.toTarget.vcomp S.toBase = schemeStackMap s)
    (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  (
    let R := structureSheafCommRing X.X.toSchPseudofunctor
  let hU : IsDeligneMumford (schemeStack C.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C.U)
  let hP : IsDeligneMumford (schemeStack C.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C.P)
  let RU := structureSheafCommRing (schemeStack C.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism C.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack C.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback C.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack C.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} C.U.ringCatSheaf.obj ((Scheme.Modules.pullback C.i).obj C.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf C.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap C.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd C.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap C.i)
        C.toSource C.toTarget C.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    ∃ U : C.U.Opens, y ∈ U ∧
      ∀ {V : Scheme.{0}} (f : V ⟶ C.U) [IsAffine V] [Etale f], Set.range f ⊆ U →
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      Epi ((Sheaf.modulePullback RU (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hU hV)).map γ)) →
    ∃ (W : RelativeConeEmbeddingChart p.left) (x : W.U),
      StackPoints.ofScheme W.toSource x = StackPoints.ofScheme C.toSource y ∧ IsAffine W.U ∧ IsAffine W.P ∧
      AlgebraicGeometry.IsIntegral W.P ∧ (∃ (s : W.P ⟶ Spec (.of K)),
        W.toTarget.vcomp S.toBase = schemeStackMap s ∧
        SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) ∧
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    (∃ (m : ℕ)
        (ι : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin m → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _) ∧
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    Epi γ := by
  intro P h
  obtain ⟨W,x,_,rest⟩ := coneSpecialization_epicNear hX hS p E κ C y s hs hd h
  exact ⟨W,x,rest⟩

end HodgeAtoms.Stack
