module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential_descent
public noncomputable section
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

private theorem traceKernel_cancel_augmentation
    {C : Type*} [Category* C] [Preadditive C]
    {A B D E F G H I M : C} (a : A ⟶ B) [IsIso a]
    (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) (f : G ⟶ H)
    (k : A ⟶ H) (m : H ⟶ M) (i : B ⟶ I) (δ : I ⟶ M)
    (hd : a ≫ b ≫ c ≫ d ≫ e ≫ f = k)
    (hk : k ≫ m = -((a ≫ i) ≫ δ)) :
    b ≫ c ≫ d ≫ e ≫ f ≫ m = -(i ≫ δ) := by
  apply (cancel_epi a).mp
  simpa only [Category.assoc, Preadditive.comp_neg] using
    (congrArg (fun w => w ≫ m) hd).trans hk

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer the negative boundary equation for a pair of maps on the
ringed square to the descended smooth differential by cancelling augmentation. -/
theorem traceKernel_curve_lift_pair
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
    let j := inducedEtaleRingedToposMorphism f' hS' hX'
    let G := inducedEtaleRingedToposMorphism F' hY hX'
    let H₀ := inducedEtaleRingedToposMorphism h' hB hS'
    let σ := (ringedToposIsoSymm (etaleRingedToposCompositionIso pStack F' hB hY hX')).trans
      ((etaleRingedToposTwoCellIso hB hX' e').trans
        (etaleRingedToposCompositionIso h' f' hB hS' hX'))
    let κ := ringedToposCotangentBaseChange φ j H₀ G σ
    let V := (modulePullback (EtaleRing (schemeStack Y)) (EtaleRing X') G).obj Ω
    ∀ {M : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing X')))}
      (E : ringedToposCotangentComplex.{u+1} j ⟶ M)
      (δ : (DerivedCategory.singleFunctor _ 0).obj V ⟶ M),
      κ ≫ E =
        -((L.map α ≫ β') ≫ δ) →
      γ ≫ J.map β ≫ J.map d ≫ c ≫ (dmCotangentPresentationIso hX' hS' f' A').inv ≫ E =
        -(β' ≫ δ) := by
  intro pStack Ω F' h' e' β β' J γ A A' c d φ α L j G H₀ σ κ V M E δ hδ
  have ha : IsIso α := (smoothEtaleCotangentComparison p hY hB).1
  exact traceKernel_cancel_augmentation (L.map α) γ (J.map β) (J.map d) c
    (dmCotangentPresentationIso hX' hS' f' A').inv κ E β' δ
    (traceKernel_curve_differential_descent p hY hB b hX hS f hf a h F e
      hX' hS' f' hf' a' k g q) hδ

end HodgeAtoms.Stack
