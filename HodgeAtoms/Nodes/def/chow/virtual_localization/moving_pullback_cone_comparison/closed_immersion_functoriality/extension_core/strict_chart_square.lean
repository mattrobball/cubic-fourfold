module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_triangle
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_comparison
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.excess_linear
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_basis
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_closure
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.term_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotientPresentation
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

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartTerms
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P] :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    (∃ (m : ℕ)
        (ι : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin m → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _) →
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let A := pull.obj P.neg
  let B := pull.obj P.zero
  A.IsQuasicoherent ∧ B.IsQuasicoherent ∧
    ∃ (A₁ B₁ : W.U.Modules),
    Scheme.Modules.isFiniteLocallyFree W.U A₁ ∧ Scheme.Modules.isFiniteLocallyFree W.U B₁ ∧
    Module.Finite Γ(W.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(W.U, ⊤) Γ(A₁, ⊤) ∧
    Module.Finite Γ(W.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(W.U, ⊤) Γ(B₁, ⊤) ∧
    (∀ q : PrimeSpectrum Γ(W.U, ⊤), Module.rankAtStalk Γ(B₁, ⊤) q = r₀) ∧
    Nonempty (uliftModulePresheaf.{1} W.U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf W.U A)
    ∧ Nonempty (uliftModulePresheaf.{1} W.U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf W.U B)
    := by
  intro P R Z split hU hP RU η pull A B
  have ma := regularSpecialization_termModel hX.1 P.neg P.neg_locallyFree W.U W.toSource
  have mb := regularSpecialization_termModel hX.1 P.zero P.zero_locallyFree W.U W.toSource
  refine ma.2.elim fun A₁ hA => mb.2.elim fun B₁ hB => ?_
  refine ⟨ma.1,mb.1,A₁,B₁,hA.1,hB.1,hA.2.1,hA.2.2.1,hB.2.1,hB.2.2.1,?_,
    hA.2.2.2,hB.2.2.2⟩
  have := hB.2.1
  have := hB.2.2.1
  let bB := hB.2.2.2.some
  obtain ⟨k,hk,he⟩ := regularSpecialization_chartSectionEval hX.1 W
  obtain ⟨e,he',_⟩ := he H.M₀
  let T := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let O := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U T.v T.isEtale
  let f := ((sliceChartFunctor hX.1 Z).obj (O.obj ⊤)).hom
  let pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (O.obj ⊤)) :=
    ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
  obtain ⟨l,hl,_⟩ := regularSpecialization_markedCoordinates hX.1 W P.zero k hk pt rfl B₁ bB
  obtain ⟨m,ι,π,hs⟩ := split
  obtain ⟨l₀,_⟩ := regularSpecialization_chartDuality W H.M₀ P.zero H.dualIso₀ ι π hs k l e hl he'
  exact coneSpecialization_excessRank H.M₀ W.point (H.V₀.rank_eq W.point) l₀

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] Sheaf.modulePullback in
theorem coneSpecialization_chartSquare
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P] :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  let add : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) →
  let hclosed := W.isClosedImmersion
  let A := pull.obj P.neg
  let B := pull.obj P.zero
  let F := normalChartEtaleModule W.U
  let N := F.obj W.i.conormal.obj
  let G := Sheaf.moduleDirectImage.{1} (SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U)
  let good := fun {A B C D : Mod((schemeStack W.U).toSchPseudofunctor)}
      (δ : A ⟶ B) (d : C ⟶ D) (u : A ⟶ C) (v : B ⟶ D) (w : u ≫ d = δ ≫ v) =>
    let f := doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) u v w
    IsIso (homologyMap f 0) ∧ Epi (homologyMap f (-1))
  ∃ (atlas : SmoothAtlas S.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf W.U)
    (diff : W.i.conormal.obj ⟶ Ω.obj),
    IsChartCotangentDifferential hS.1 atlas W Ω.obj diff ∧
    ∃ (t : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf W.U N)
      (_ : isChartEtaleModuleComparison W.U _ N t (F.map W.i.conormalObjIsoPullbackKer.inv))
      (j : M ≅ N),
      (∀ (V : W.U.Opens) (z : ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val.obj (op V)),
        (G.map j.hom).val.app (op (AsSmall.equiv.functor.obj V)) (modelM.hom.app (op V) (ULift.up z)) =
          t.hom.app (op V) (ULift.up z)) ∧
      ∃ (v : B ⟶ F.obj Ω.obj) (w : (γ ≫ j.hom) ≫ F.map diff = pull.map P.differential ≫ v),
        good (pull.map P.differential) (F.map diff) (γ ≫ j.hom) v w := by
  intro P
  dsimp only
  intro M modelM I closed γ hend hrep
  let hclosed := W.isClosedImmersion
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let C := chosenRelativeConeChartQuotientPresentation hS.1 hS.1.nonempty_smoothAtlas.some W
  let d : W.i.conormal ⟶ C.tangentDual := ObjectProperty.homMk C.differential
  let P' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := W.toTarget) hP hS.1 C.smoothAtlas
  let U' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := W.toSource.vcomp p.left) hU hS.1 C.smoothAtlas
  have tri := regularSpecialization_markedTriangle W hS.1 C.smoothAtlas
    C.tangentDual d C.cotangentModel
  let t := tri.choose
  let sm := tri.choose_spec.choose
  let cl := tri.choose_spec.choose_spec.choose
  have tr := tri.choose_spec.choose_spec.choose_spec
  have hh := regularSpecialization_chartHomology hX.1 hS.1 E P W
  refine ⟨C.smoothAtlas,C.tangentDual,d.hom,C.cotangentModel,t,tr.1,?_⟩
  have cmp := regularSpecialization_nativeComparison hX.1 hS.1 E.presentation W P' U'
    ((normalChartEtaleModule W.U).map d.hom) t sm cl tr.2.1 tr.2.2 M modelM I closed hend
    (Y := P.neg) (Y₀ := P.zero) P.differential (P.iso.hom ≫ E.morphism) hh.1 hh.2
  dsimp only at cmp
  exact cmp γ _ rfl hrep

end HodgeAtoms.Stack
