module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A conormal frame and a distinguished chart triangle with normalized
closed end determine a strict square realizing the given frame. -/
theorem regularSpecialization_strictFrameData {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [IsClosedImmersion chart.i] (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p)) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
    let EU := SheafOfModules.{1} OU
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let L := A.cotangentObject hX hS
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ EU := Sheaf.modulePullback R RU η
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let LP := (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS)
    let LI := I'.cotangentObject hU hP.isAlgebraicStack
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let Z := (normalSheafChartEtaleObject chart).object
    let trivialChart := ((schemeEtaleComparisonFunctor chart.U).obj (Scheme.Etale.mk (𝟙 chart.U))).object
    let opensSite := zariskiRestrictionSiteFunctor (schemeStack chart.U).toSchPseudofunctor chart.U trivialChart.v trivialChart.isEtale
    let opens : chart.U.Opens ≌ AsSmall.{1} chart.U.Opens := AsSmall.equiv
    let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    ∀ {M G : EU} (d : M ⟶ G)
      (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U M)
      (smooth : LP ≅ S₀.obj G)
      (closed' : (τ.truncGE (-1)).obj LI ≅ (S₀.obj M)⟦(1 : ℤ)⟧),
      isChartConormalEnd chart.i I' M modelM closed' →
      Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
        (normalChartImmersionCotangentMap hS chart hU hP U I')
        ((τ.truncGEπ (-1)).app LI ≫ closed'.hom ≫
          (S₀.map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈ distTriang (DerivedCategory.{1} EU) →
        ∀ {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (r₀ : Y ⟶ Y₀)
          (ψ : DerivedCategory.Q.obj (double r₀ Stacks.ComplexShape.upIntRelNegOneZero) ⟶ L)
          (_ : IsIso ((DerivedCategory.homologyFunctor EU 0).map (D.map ψ)))
          (_ : Epi ((DerivedCategory.homologyFunctor EU (-1)).map (D.map ψ)))
          (N : StackFiniteLocallyFreeModule X)
          (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
          {n : ℕ} (w : Fin n → Γ(chart.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op chart.point)),
          IsConormalFrame hX hS A r₀ ψ N dualIso chart w s →
  ∃ (T : SheafOfModules.{1} (ringCatSheaf RU))
    (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf chart.U T)
    (γ : pull.obj Y ⟶ T)
    (e : Fin n → Y.val.obj (op Z))
    (pt : (sectionPairPresheaf chart.toSource Z hX hU).obj (op (opensSite.obj ⊤)))
    (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub chart.toSource hX hU Y Z (opensSite.obj ⊤) pt (e k)) =
      (uD.hom.app T).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up
        (Scheme.Modules.Hom.app chart.i.conormalObjIsoPullbackKer.hom ⊤ (w k))))) ∧
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e k) ∧
    (∀ i k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    (∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op chart.U) (𝟙 chart.U)) = s k) ∧
          ∃ (b : T ≅ M),
            (∀ (W : chart.U.Opens) (s : ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val.obj (op W)),
              ((Sheaf.moduleDirectImage (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U)).map
                b.hom).val.app (op (AsSmall.equiv.functor.obj W))
                  (r.hom.app (op W) (ULift.up s)) = modelM.hom.app (op W) (ULift.up s)) ∧
            ∃ (v : pull.obj Y₀ ⟶ G) (w : (γ ≫ b.hom) ≫ d = pull.map r₀ ≫ v),
              IsIso (homologyMap (doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) (γ ≫ b.hom) v w) 0) ∧
              Epi (homologyMap (doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) (γ ≫ b.hom) v w) (-1)) := by
  refine fun {M G} d modelM smooth closed' hclosed ht
    {Y Y₀} r₀ ψ h₀ h₁ N dualIso {n} w s hframe => ?_
  have H := (isConormalFrame_iff (X := X) (S := S) hX hS A r₀ ψ N dualIso chart w s).mp hframe
  refine H.elim fun T h => h.elim fun r h => h.elim fun I h => h.elim fun closed h =>
    h.elim fun γ h => h.elim fun e h => h.elim fun pt h => h.elim fun ι h => h.elim fun π h =>
    h.elim fun t h => ?_
  rcases h with ⟨hI, hγ, ⟨f, hf, hp, _⟩, hw, hs, he, ht', hval⟩
  refine ⟨T, r, γ, e, pt, ι, π, t, hp.trans (congrArg EtaleSiteHom.φ hf), hw, hs, he, ht', hval, ?_⟩
  exact regularSpecialization_nativeComparison hX hS A chart P U d modelM smooth closed' hclosed ht
    T r I closed hI r₀ ψ h₀ h₁ γ _ rfl hγ

end HodgeAtoms.Stack
