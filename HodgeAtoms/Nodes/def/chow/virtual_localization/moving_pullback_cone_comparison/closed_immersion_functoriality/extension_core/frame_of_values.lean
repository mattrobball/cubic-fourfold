module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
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

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem coneSpecialization_frameOfValues (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (ψ : DerivedCategory.Q.obj (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶
      A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ Y.dual)
    (c : RelativeConeEmbeddingChart p) {n : ℕ} (w : letI := c.isClosedImmersion; Y.val.obj (op (normalSheafChartEtaleObject c).object) → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → N.carrier.val.obj (op c.point)) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  ∀ e : Fin n → Y.val.obj (op (normalSheafChartEtaleObject c).object),
  (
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
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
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
        (etaleSectionPullbackPub c.toSource hX hU Y Z (opensSite.obj ⊤) pt k) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := c.isClosedImmersion; Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ (w k)))))) →
  (
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  ∃ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj Y ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e k) ∧
    (∀ i k, evaluateSheafDualSection R Y Z (e k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)) = s k) → IsConormalFrame hX hS A d ψ N dualIso c (fun i => w (e i)) s := by
  refine fun e hrep hsplit => isConormalFrame_of_parts hX hS A d ψ N dualIso c _ s ⟨e, ?_, hsplit⟩
  refine hrep.elim fun M h => h.elim fun model h => h.elim fun I h =>
    h.elim fun closed h => h.elim fun γ h => h.elim fun pt h => ?_
  exact ⟨M, model, I, closed, γ, pt, h.1, h.2.1, h.2.2.1, fun i => h.2.2.2 (e i)⟩

end HodgeAtoms.Stack
