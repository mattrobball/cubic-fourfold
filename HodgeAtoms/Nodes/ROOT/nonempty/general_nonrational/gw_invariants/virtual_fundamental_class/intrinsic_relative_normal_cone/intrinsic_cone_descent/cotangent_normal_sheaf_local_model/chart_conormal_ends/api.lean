module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends

/-!
# The conormal truncation on classes, spelled out
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- For a conormal truncation, every section of the kernel has a cycle in the polynomial resolution
whose class goes to the class of the section. -/
theorem isCotangentConormalTruncation.exists_homology_value
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (V : C)
    (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles (-1)).val.obj (op V),
      ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V) z =
        cotangentConormalCycleValue φ V
          ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C)
            ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
              (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app
                (ringCatSheaf B)))).val.app (op V) s) ∧
      ((cotangentCochainComplexOfSheafMap φ).homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app
          (cotangentCochainComplexOfSheafMap φ) ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
              (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≫ e.hom ≫
            (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
              (cotangentKernelInQuotientRing φ)).hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
          (cotangentKernelInQuotientRing φ)).val.app (op V) z =
      ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B))).unit.app
        (cotangentKernelInSourceRing φ)).val.app (op V) s :=
  he V s

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of `isCotangentConormalTruncation`: every section of the source
kernel is represented by its conormal cycle, and the mapped truncation sends it
to the adjunction unit image of that section. -/
theorem isCotangentConormalTruncation_iff
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧) :
    isCotangentConormalTruncation φ e ↔
      let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
      let AMod := SheafOfModules.{w} (ringCatSheaf A)
      let BMod := SheafOfModules.{w} (ringCatSheaf B)
      let K : AMod := cotangentKernelInSourceRing φ
      let Q : BMod := cotangentKernelInQuotientRing φ
      let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app K
      let L := cotangentCochainComplexOfSheafMap φ
      let H := DerivedCategory.homologyFunctor BMod (-1)
      let shift := ((DerivedCategory.singleFunctors BMod).shiftIso 1 (-1) 0 (by simp)).app Q
      let trunc := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj L)
      let comparison := L.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors BMod (-1)).inv.app L ≫
        H.map (trunc ≫ e.hom ≫ shift.hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso BMod (-1)).hom.app Q
      ∀ (V : C) (s : K.val.obj (op V)),
        ∃ z : (L.cycles (-1)).val.obj (op V),
          (L.iCycles (-1)).val.app (op V) z =
            cotangentConormalCycleValue φ V
              ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s) ∧
          comparison.val.app (op V) z = η.val.app (op V) s :=
  Iff.rfl

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of `isChartConormalEnd`: it gives the Zariski model of the ideal, the kernel
comparison, the map to the conormal module, the identification with the target module, the
conormal truncation, and the factorization of the comparison map. -/
theorem isChartConormalEnd_iff {U P : Scheme.{u}} (i : U ⟶ P)
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (realization : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    ∀ (comparison : ((τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor D 0).obj M)⟦(1 : ℤ)⟧)),
      isChartConormalEnd i I M realization comparison ↔
      let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
      let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
      let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
      let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
      let G := Sheaf.modulePullback.{u+1} _ _ g
      let IE := (normalChartEtaleModule P).obj i.ker.sheaf
      let K := cotangentKernelInSourceRing.{u+1} g.structureMap
      let Q := cotangentKernelInQuotientRing.{u+1} g.structureMap
      let L := cotangentCochainComplexOfSheafMap.{u+1} g.structureMap
      let S := DerivedCategory.singleFunctor D 0
      ∃ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf P IE)
          (k : F.obj IE ≅ K) (m : G.obj IE ⟶ Q) (c : Q ≅ M)
          (e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj L) ≅ (S.obj Q)⟦(1 : ℤ)⟧),
        isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) ∧
        isChartCotangentKernelComparison i k ∧ isChartConormalModuleMap i k m ∧
        isChartModulePullbackMap i i.ker.sheaf IE M rP realization (m ≫ c.hom) ∧
        isCotangentConormalTruncation.{u+1} g.structureMap e ∧
        comparison.hom = (τ.truncGE (-1)).map (@schemeCotangentPresentationIso U P i I loc).inv ≫
          e.hom ≫ (S.map c.hom)⟦(1 : ℤ)⟧' := by
  intro hP hU D τ comparison
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
  let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
  let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
  let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
  let G := Sheaf.modulePullback.{u+1} _ _ g
  let IE := (normalChartEtaleModule P).obj i.ker.sheaf
  let K := cotangentKernelInSourceRing.{u+1} g.structureMap
  let Q := cotangentKernelInQuotientRing.{u+1} g.structureMap
  let L := cotangentCochainComplexOfSheafMap.{u+1} g.structureMap
  let S := DerivedCategory.singleFunctor D 0
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The ideal inclusion determines the kernel comparison uniquely. -/
theorem isChartCotangentKernelComparison.unique {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    ∀ (e e' : F.obj ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1} g.structureMap),
      isChartCotangentKernelComparison i e → isChartCotangentKernelComparison i e' → e = e' := by
  intro hP hU g A inverseImage F e e' h h'
  let φ := g.structureMap
  let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u+1} _).inv.app (ringCatSheaf (EtaleRing U))
  apply Iso.ext
  apply (cancel_mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u+1} (F := 𝟭 _) ψ))).mp
  exact Eq.trans (show _ = chartCotangentIdealInclusion i from h) (Eq.symm h')

end HodgeAtoms.Stack
