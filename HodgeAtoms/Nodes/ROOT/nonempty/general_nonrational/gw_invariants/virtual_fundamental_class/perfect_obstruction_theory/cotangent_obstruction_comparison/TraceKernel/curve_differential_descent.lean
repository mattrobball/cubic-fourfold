module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false in
/-- On an arbitrary DM square under a representable map to an algebraic
stack, the pulled differential computes the ringed cotangent map after
smooth augmentation and conversion from the presentation. -/
theorem traceKernel_curve_differential_descent
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
    {X' S' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    (f' : St X' ⟶ St S') (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    (k : St S' ⟶ St S) (g : St X' ⟶ St X)
    (q : g ≫ f ≅ f' ≫ k)
    [locX' : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X')))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let F' : St X' ⟶ St (schemeStack Y) := g ≫ F
    let h' : St S' ⟶ St (schemeStack B) := k ≫ h
    let e' : F' ≫ pStack ≅ f' ≫ h' :=
      letI : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom) := by
        dsimp [CategoryTheory.Bicategory.rightAdjointSquare.hcomp]
        infer_instance
      asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom)
    let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
    let β' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F' hY hX') 0 Ω
    let J := @dmStackDerivedPullback X X' g hX hX' locX locX'
    let γ := (@dmDerivedPullbackCompIso (schemeStack Y) X X' F g hY hX hX'
        locY locX locX').hom.app ((DerivedCategory.singleFunctor _ 0).obj Ω)
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS'.isAlgebraicStack a'
    let c := (@RelativeDmCotangentDescent X S X' S'
      hX hX' hS hS'.isAlgebraicStack f f' g k q A A' locX locX').val
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S
      hX hS f hf a h F e locY locX).val
    let φ := inducedEtaleRingedToposMorphism pStack hB hY
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
    let L := dmStackDerivedPullback F' hY hX'
    L.map α ≫ γ ≫ J.map β ≫ J.map d ≫ c ≫ (dmCotangentPresentationIso hX' hS' f' A').inv =
      ringedToposCotangentBaseChange φ (inducedEtaleRingedToposMorphism f' hS' hX')
        (inducedEtaleRingedToposMorphism h' hB hS') (inducedEtaleRingedToposMorphism F' hY hX')
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso pStack F' hB hY hX')).trans
          ((etaleRingedToposTwoCellIso hB hX' e').trans
            (etaleRingedToposCompositionIso h' f' hB hS' hX'))) := by
  intro pStack Ω F' h' e' β β' J γ A A' c d φ α L
  have hn := smoothTargetRelativeDifferential_naturality p hY hB b hX hS f hf a h F e
    hX' hS'.isAlgebraicStack f' hf' a' k g q
  dsimp only at hn
  rw [← Category.assoc (J.map β), ← Functor.map_comp, ← Category.assoc (J.map _),
    ← Category.assoc γ, ← hn, Category.assoc β']
  exact traceKernel_curve_differential p hY hB b hX' hS' f' hf' a' h' F' e'

end HodgeAtoms.Stack
