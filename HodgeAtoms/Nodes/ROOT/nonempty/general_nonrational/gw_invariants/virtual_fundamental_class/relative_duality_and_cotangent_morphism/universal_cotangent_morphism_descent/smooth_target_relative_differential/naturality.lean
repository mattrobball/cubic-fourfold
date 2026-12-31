module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.hcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_pasting
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option maxHeartbeats 650000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pasting any invertibly commuting square with the smooth-target square
commutes with the relative differential after transport of its source. -/
@[blueprint "smooth_target_relative_differential_naturality"]
theorem smoothTargetRelativeDifferential_naturality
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
    {X' S' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X') (hS' : IsAlgebraicStack S')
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
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
    let c := (@RelativeDmCotangentDescent X S X' S'
      hX hX' hS hS' f f' g k q A A' locX locX').val
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S
      hX hS f hf a h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X' S'
      hX' hS' f' hf' a' h' F' e' locY locX').val
    β' ≫ d' = γ ≫ J.map (β ≫ d) ≫ c := by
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
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack b
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
  let c₀ := (@RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
    hY hX hB.isAlgebraicStack hS pStack f F h e A A' locY locX).val
  let A₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
  let A₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
  let c := (@RelativeDmCotangentDescent X S X' S'
    hX hX' hS hS' f f' g k q A₁ A₁' locX locX').val
  let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S
    hX hS f hf a h F e locY locX).val
  let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X' S'
    hX' hS' f' hf' a' h' F' e' locY locX').val
  change β' ≫ d' = γ ≫ J.map (β ≫ d) ≫ c
  rw [smoothTargetRelativeDifferential_value]
  rw [smoothTargetRelativeDifferential_value]
  let α := DerivedCategory.Q.map
    (cotangentDegreeZeroAugmentation_existsUnique (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).choose
  have hα : IsIso α := (smoothEtaleCotangentComparison p hY hB).1
  let i := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A locY
  let v := @inv _ _ _ _ α hα ≫ i.hom
  let J₀ := @dmStackDerivedPullback (schemeStack Y) X F hY hX locY locX
  let Jcomp := @dmStackDerivedPullback (schemeStack Y) X' (Pseudofunctor.StrongTrans.vcomp g F) hY hX' locY locX'
  let K := @dmDerivedPullbackCompIso (schemeStack Y) X X' F g hY hX hX' locY locX locX'
  have hp : IsRepresentableWith (fun _ _ _ => True) pStack :=
    scheme_to_DMStack_representable hB Y pStack
  have h_paste := @relativeCotangentPasting
    (schemeStack Y) (schemeStack B) X S X' S'
    hY hX hX' hB.isAlgebraicStack hS hS'
    pStack f f' hp hf hf'
    h F k g e q b a a'
  let descentVal := fun sq : F' ≫ pStack ≅ f' ≫ h' =>
    (@RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X' S'
      hY hX' hB.isAlgebraicStack hS' pStack f' F' h' sq A A₁' locY locX').val
  let c' := descentVal e'
  have hIso : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom) := by
    dsimp [CategoryTheory.Bicategory.rightAdjointSquare.hcomp]
    infer_instance
  have h_comp_iso := rightAdjointSquare_hcomp_iso_paste e q hIso
  have h_paste' : c' =
      K.hom.app (A.cotangentObject hY hB.isAlgebraicStack) ≫ J.map c₀ ≫ c := by
    change descentVal (asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom)) = _
    rw [h_comp_iso]
    exact h_paste
  have h_nat : Jcomp.map v ≫ K.hom.app (A.cotangentObject hY hB.isAlgebraicStack) =
      γ ≫ J.map (J₀.map v) := by
    change Jcomp.map v ≫ K.hom.app (A.cotangentObject hY hB.isAlgebraicStack) =
      K.hom.app ((DerivedCategory.singleFunctor _ 0).obj Ω) ≫
        (dmStackDerivedPullback g hX hX').map ((dmStackDerivedPullback F hY hX).map v)
    exact K.hom.naturality v
  change Jcomp.map v ≫ c' = γ ≫ J.map (J₀.map v ≫ c₀) ≫ c
  calc
    Jcomp.map v ≫ c' = Jcomp.map v ≫ K.hom.app (A.cotangentObject hY hB.isAlgebraicStack) ≫
        J.map c₀ ≫ c := by rw [h_paste']
    _ = γ ≫ J.map (J₀.map v) ≫ J.map c₀ ≫ c := by
      rw [← Category.assoc, h_nat, Category.assoc]
    _ = γ ≫ J.map (J₀.map v ≫ c₀) ≫ c := by
      conv_lhs =>
        arg 2
        rw [← Category.assoc]
      rw [← Functor.map_comp]

end HodgeAtoms.Stack
