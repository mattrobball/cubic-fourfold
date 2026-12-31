module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.free_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.epic_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_representative
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_frame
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
theorem coneSpecialization_epiNear
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (C : RelativeConeEmbeddingChart p.left) (y : C.U) [IsAffine C.U] [IsAffine C.P]
    [AlgebraicGeometry.IsIntegral C.P] (s : C.P ⟶ Spec (.of K))
    (hs : C.toTarget.vcomp S.toBase = schemeStackMap s)
    (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) (hpos : 0 ≤ b + (r₀ : ℤ))
    (V : C.U.Opens) (hV : y ∈ V) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    ∃ (W : RelativeConeEmbeddingChart p.left) (x : W.U),
      (∃ t : W.point ⟶ C.point, Etale t.base ∧ t.base x = y ∧ Set.range t.base ⊆ V) ∧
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
  intro P
  let n := (b + (r₀:ℤ)).toNat
  have := SmoothOfRelativeDimension.smooth n s
  obtain ⟨Good,loc,prop⟩ := coneSpecialization_ambientRestriction (p := p) C y s V hV
  obtain ⟨S₀,hS₀,hfree⟩ := exists_double_finiteFree P.neg_locallyFree P.zero_locallyFree
    (normalSheafChartEtaleObject C).object
  obtain ⟨a,θ,q,f,het,⟨u,hu⟩,heq,_,hf,_,_,hg⟩ := regularSpecialization_chosenSquare hX.1 C y Good loc hS₀
  have hu₀ := hu
  rw [heq] at hu
  obtain ⟨hr,_,hinc⟩ := prop _ _ hg
  obtain ⟨h₁,hs',hd'⟩ := coneSpecialization_refinedDimension (p := p) q u s hs n hd
  rw [hu] at h₁
  have := SmoothOfRelativeDimension.smooth n (q.r ≫ s)
  obtain ⟨Good',loc',prop'⟩ := coneSpecialization_ambientRestriction (p := p) a u (q.r ≫ s) ⊤ trivial
  obtain ⟨W,θ',q',ha,hp,het',⟨x,hx⟩,he',hg',⟨m,w,l,hframe⟩,split⟩ :=
    regularSpecialization_chosenFrame hX.1 hS.1 E.presentation P E.morphism H.M₁ H.dualIso₁ a u Good' loc' (hfree f hf)
  have hx₀ := hx
  rw [he'] at hx
  obtain ⟨hr',hi',_⟩ := prop' _ _ hg'
  obtain ⟨h₂,hs'',hd''⟩ := coneSpecialization_refinedDimension (p := p) q' x (q.r ≫ s) hs' n hd'
  rw [hx] at h₂
  obtain ⟨_, ⟨M,r,I,j,γ,pt,hend,hγ,_⟩,_⟩ :=
    IsConormalFrame.parts hX.1 hS.1 E.presentation P.differential (P.iso.hom ≫ E.morphism) H.M₁ H.dualIso₁ W w l hframe
  obtain ⟨γ',hγ',hepi⟩ := coneSpecialization_adjustRepresentative hX hS p E H κ W x _ hd'' hpos split M r I j γ hend hγ
  obtain ⟨D,z,⟨t,ht,hz⟩,hdz,rest⟩ := coneSpecialization_epicNear hX hS p E κ W x _ hs'' hd''
    ⟨M,r,I,j,γ',hend,hγ',hepi⟩
  refine ⟨D,z,⟨t ≫ θ' ≫ θ, ?_, ?_, ?_⟩,hdz.trans (h₂.trans h₁),rest⟩
  · change Etale (t.base ≫ θ'.base ≫ θ.base)
    infer_instance
  · change θ.base (θ'.base (t.base z)) = y
    rw [hz, hx₀, hu₀]
  · rintro _ ⟨v,rfl⟩
    change θ.base (θ'.base (t.base v)) ∈ V
    rw [heq]
    exact hinc _ ⟨a.i (θ'.base (t.base v)), congrArg (fun l : a.U ⟶ C.P => l (θ'.base (t.base v))) q.isPullback.w⟩

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_epiRepresentative
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (C : RelativeConeEmbeddingChart p.left) (y : C.U) [IsAffine C.U] [IsAffine C.P]
    [AlgebraicGeometry.IsIntegral C.P] (s : C.P ⟶ Spec (.of K))
    (hs : C.toTarget.vcomp S.toBase = schemeStackMap s)
    (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) (hpos : 0 ≤ b + (r₀ : ℤ)) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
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
  intro P
  obtain ⟨W,x,_,rest⟩ := coneSpecialization_epiNear hX hS p E H κ C y s hs hd hpos ⊤ trivial
  exact ⟨W,x,rest⟩

end HodgeAtoms.Stack
