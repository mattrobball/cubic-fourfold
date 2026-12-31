module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_frame_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_square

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
/-- A marked chart triangle gives a strict comparison in section coordinates
that also evaluate the dual bundles at the chosen frame. -/
theorem regularSpecialization_chartCoordinates {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [IsClosedImmersion chart.i] [IsAffine chart.U] (P : RelativeDmCotangentPresentation chart.toTarget)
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
    let B := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    let bundle := fun M => B.obj (stackFiniteLocallyFree_toEtale M)
    let j := Functor.elementsMk Z.V.obj (op chart.U) (𝟙 chart.U)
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
  ∃ (Q : DifferentialStackModules X ⥤ DifferentialStackModules (schemeStack chart.U))
    (σ : ∀ W : DifferentialStackModules X, W.val.obj (op Z) → (Q.obj W).val.obj (op (opensSite.obj ⊤)))
    (k : R.obj.obj (op Z) ≃+* Γ(chart.U, ⊤)),
    Q = pull ∧
      (∀ M : StackFiniteLocallyFreeModule X,
        ∃ e : (bundle M).val.obj (op Z) ≃+ M.carrier.val.obj (op chart.point),
          (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z),
            e (stackFiniteLocallyFree_toEtaleSection M (op Z) t) = t.1 j) ∧
      (∀ (W : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) W →
        (Q.obj W).IsQuasicoherent ∧ ∃ V₁ : chart.U.Modules,
        Scheme.Modules.isFiniteLocallyFree chart.U V₁ ∧ Module.Finite Γ(chart.U, ⊤) Γ(V₁, ⊤) ∧
        Module.Projective Γ(chart.U, ⊤) Γ(V₁, ⊤) ∧
        Nonempty (uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf chart.U (Q.obj W))) ∧
      (∀ (W : DifferentialStackModules X) (V₁ : chart.U.Modules)
        (bV : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf chart.U (Q.obj W)),
        ∃ l : W.val.obj (op Z) ≃+ Γ(V₁, ⊤),
          (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
          ∀ x, cast (etaleZariskiDirectImage_obj_eq_top chart.U (Q.obj W) ⊤)
            (bV.hom.app (op ⊤) (ULift.up (l x))) = σ W x) ∧
    (∀ x, σ Y₀ (r₀.val.app (op Z) x) =
      (Q.map r₀).val.app (op (opensSite.obj ⊤)) (σ Y x)) ∧
  ∃ (T : SheafOfModules.{1} (ringCatSheaf RU))
    (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf chart.U T)
    (γ : Q.obj Y ⟶ T)
    (e : Fin n → Y.val.obj (op Z))
    (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (σ Y (e k)) =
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
            ∃ (v : Q.obj Y₀ ⟶ G) (w : (γ ≫ b.hom) ≫ d = Q.map r₀ ≫ v),
              IsIso (homologyMap (doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) (γ ≫ b.hom) v w) 0) ∧
              Epi (homologyMap (doubleMap Stacks.ComplexShape.upIntRelNegOneZero (by decide) (γ ≫ b.hom) v w) (-1)) := by
  refine fun {M G} d modelM smooth closed' hclosed ht
    {Y Y₀} r₀ ψ h₀ h₁ N dualIso {n} w s hframe => ?_
  have data := regularSpecialization_strictFrameData hX hS A chart P U d modelM smooth closed' hclosed ht
    r₀ ψ h₀ h₁ N dualIso w s hframe
  refine data.elim fun T h => h.elim fun r h => h.elim fun γ h => h.elim fun e h =>
    h.elim fun pt h => h.elim fun ι h => h.elim fun π h => h.elim fun t h => ?_
  rcases h with ⟨hp, hw, hs, he, ht', hval, strict⟩
  obtain ⟨k, hk, models, coords, nat⟩ := regularSpecialization_pulledSquare hX chart pt hp
  refine ⟨_, (fun W => etaleSectionPullbackPub chart.toSource hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)) W (normalSheafChartEtaleObject chart).object _ pt), k, rfl, hk, models, coords, nat Y Y₀ r₀, T, r, γ, e, ι, π, t, hw, hs, he, ht', hval, strict⟩

end HodgeAtoms.Stack
