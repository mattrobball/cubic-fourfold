module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- The conormal component is represented by a cochain map on this chart,
and the negative term on the chart has a finite splitting. -/
def HasConormalRepresentative (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (c : RelativeConeEmbeddingChart p) : Prop :=
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y ⟶ M)
    (n : ℕ)
    (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))))),
    isChartConormalEnd c.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) M
      (D.map ψ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap c.i)
        c.toSource c.toTarget c.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    ∑ k, π k ≫ ι k = 𝟙 _

set_option backward.isDefEq.respectTransparency false in
/-- Each coordinate functional on the slice comes from an étale section of the dual model. -/
theorem exists_conormalFrameDual {Y : Mod(X.toSchPseudofunctor)}
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {n : ℕ}
    (e : Fin n → Y.val.obj (op Z))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z))))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    ∀ i, ∃ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z),
      ∀ k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) t)) =
        (π i).val.app (op (Over.mk (𝟙 Z))) (e k) := by
    intro R i
    let x := (Y.ihomObjEquiv (𝟙_ _) Z).symm (π i)
    obtain ⟨t, ht⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective N (op Z)).2
      (dualIso.inv.val.app (op Z) x)
    refine ⟨t, fun k => ?_⟩
    have hx : dualIso.hom.val.app (op Z) (dualIso.inv.val.app (op Z) x) = x :=
      Stacks.SheafOfModules.iso_inv_hom_app_apply dualIso.symm _ x
    rw [ht, hx]
    refine (evaluateSheafDualSection_eq Y Z (e k) x).trans ?_
    exact congrArg (fun g : Y.over Z ⟶ (𝟙_ (SheafOfModules.{1} (ringCatSheaf R))).over Z =>
      g.val.app (op (Over.mk (𝟙 Z))) (e k)) ((Y.ihomObjEquiv (𝟙_ _) Z).apply_symm_apply (π i))

set_option backward.isDefEq.respectTransparency false in
/-- Every section at the top open of the chart model comes from a conormal section. -/
theorem exists_conormalFrameValues {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i]
    (M : Mod((schemeStack U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M) :
  let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U trivialChart.v trivialChart.isEtale
  let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∀ x : M.val.obj (op (opensSite.obj ⊤)), ∃ w : Γ(i.conormal.obj, ⊤),
    x = (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤)
      (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w))) := by
    intro trivialChart opensSite opens eps uD x
    obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso
      ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)))).2 x
    let z := modelM.inv.app (op ⊤) v
    have hz : modelM.hom.app (op ⊤) z = v :=
      Stacks.PresheafOfModules.iso_hom_app_inv_apply modelM _ v
    have : IsIso (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp i.conormalObjIsoPullbackKer.isIso_hom) ⊤
    obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤)).2 z.down
    exact ⟨w, by rw [hw]; rw [show ULift.up z.down = z from rfl, hz]; exact hv.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Realize a finite splitting by sections and its projections by dual sections. -/
theorem exists_conormalFrameSections (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) (hc : HasConormalRepresentative hX hS A d ψ c) :
    ∃ (n : ℕ) (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
      (s : Fin n → N.carrier.val.obj (op c.point)), IsConormalFrame hX hS A d ψ N dualIso c w s := by
  classical
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  obtain ⟨M, modelM, I, closed, γ, n, ι, π, hend, hrep, hsum⟩ := hc
  let f := ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom
  let pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤)) :=
    ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
  let e : Fin n → Y.val.obj (op Z) := fun k =>
    (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z))))
  choose t ht using exists_conormalFrameDual N dualIso Z e π
  have := c.isClosedImmersion
  choose w hw using fun k => exists_conormalFrameValues c.i M modelM
    (γ.val.app (op (opensSite.obj ⊤))
      (etaleSectionPullbackPub c.toSource hX hU Y Z (opensSite.obj ⊤) pt (e k)))
  exact ⟨n, w, fun k => (t k).1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)),
    M, modelM, I, closed, γ, e, pt, ι, π, t, hend, hrep,
    ⟨f, rfl, rfl, fun _ _ => HEq.rfl⟩, hw, hsum, fun _ => rfl, ht, fun _ => rfl⟩

/-- Unfold the conormal representative condition into the cochain and splitting data. -/
theorem hasConormalRepresentative_iff (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (c : RelativeConeEmbeddingChart p) :
    HasConormalRepresentative hX hS A d ψ c ↔
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y ⟶ M)
    (n : ℕ)
    (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))))),
    isChartConormalEnd c.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) M
      (D.map ψ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap c.i)
        c.toSource c.toTarget c.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    ∑ k, π k ≫ ι k = 𝟙 _ := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The conormal frame predicate records a representative in degree minus one, its prescribed images on the chart, and a dual family realizing the specified sections. -/
theorem isConormalFrame_iff (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
    IsConormalFrame hX hS A d ψ N dualIso c w s ↔
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback c.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf c.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y ⟶ M)
    (e : Fin n → Y.val.obj (op Z))
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤)))
    (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    isChartConormalEnd c.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) M
      (D.map ψ ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap c.i)
        c.toSource c.toTarget c.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub c.toSource hX hU Y Z (opensSite.obj ⊤) pt (e k)) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k))))) ∧
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e k) ∧
    (∀ i k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)) = s k := by
  rfl

end HodgeAtoms.Stack
