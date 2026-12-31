module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_shrink_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_restrict_split
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.restrict_representative
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pairing_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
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

set_option cleanup.letToHave false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- The dual splitting restricts with its original pairing and the prescribed big-site point values. -/
theorem coneSpecialization_frameShrinkDual (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p}
    (sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W W') {n : ℕ}
    (s : Fin n → N.carrier.val.obj (op W.point))
    (y : Fin n → P.neg.val.obj (op (normalSheafChartEtaleObject W).object)) :
  let g := 𝟙 X.toSchPseudofunctor
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX).obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let a₀ := Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫
    Sheaf.modulePullbackIdIso (structureSheafCommRing X.toSchPseudofunctor)
  let y' := fun k => (a₀.hom.app P.neg).val.app (op Z₂)
    (etaleSectionPullbackPub g hX hX P.neg Z₁ Z₂ u (y k))
  let s₂ := fun k => N.carrier.val.map sq.pointMap.op (s k)
  (
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  ∃ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj P.neg))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj P.neg ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = y k) ∧
    (∀ i k, evaluateSheafDualSection R P.neg Z (y k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = s k) →
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W').object
  ∃ (ι : Fin n → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶
      (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj P.neg))
    (π : Fin n → ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).obj P.neg ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z)))))
    (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z)),
    ∑ k, π k ≫ ι k = 𝟙 _ ∧
    (∀ k, (ι k).val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = y' k) ∧
    (∀ i k, evaluateSheafDualSection R P.neg Z (y' k)
        (dualIso.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (t i))) =
      (π i).val.app (op (Over.mk (𝟙 Z))) ((ι k).val.app (op (Over.mk (𝟙 Z)))
        (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))))) ∧
    ∀ k, (t k).1 (Functor.elementsMk Z.V.obj (op W'.U) (𝟙 W'.U)) = s₂ k := by
  intro g Z₁ Z₂ u a₀ y' s₂ h
  obtain ⟨ι, π, b, hs, hy, he, hb⟩ := h
  let R := structureSheafCommRing X.toSchPseudofunctor
  let t : Z₂ ⟶ Z₁ := ⟨AlgSpace.ofScheme.map sq.h, (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := (schemeStack W'.U).toSchPseudofunctor) (b := X.toSchPseudofunctor) W'.toSource).symm ≪≫ sq.c₁ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource⟩

  obtain ⟨ι', π', hs', hι, hπ⟩ :=
    coneSpecialization_frameRestrictSplit (ringCatSheaf R) P.neg t ι π hs
  have hval (k) : y' k = P.neg.val.map t.op (y k) :=
    coneSpecialization_chartRestrictionValue hX P.neg sq (y k)
  refine ⟨ι', π', fun k => (stackFiniteLocallyFree_etalePresheaf N.carrier).map t.op (b k),
    hs', ?_, ?_, ?_⟩
  · intro k
    exact (hι k).trans ((congrArg (P.neg.val.map t.op) (hy k)).trans (hval k).symm)
  · intro i k
    let x := stackFiniteLocallyFree_toEtaleSection N (op Z₁) (b i)
    have hm := evaluateSheafDualSection_map (R := R) (M := P.neg) t (y k) (dualIso.hom.val.app (op Z₁) x)
    have hn := PresheafOfModules.naturality_apply dualIso.hom.val t.op x
    erw [hval k, stackFiniteLocallyFree_toEtaleSection_naturality N t.op (b i), hn, hm,
      he i k, hι k, hπ]
    rfl
  · intro k
    exact (coneSpecialization_restrictPointValue N W W' sq (b k)).trans
      (congrArg (N.carrier.val.map sq.pointMap.op) (hb k))

end HodgeAtoms.Stack
