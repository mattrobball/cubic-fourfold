module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_congr
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
/-- Pulling back a smooth-target relative differential along any commuting square `(g, k, q)` and
postcomposing with the descended cotangent map yields the pulled-back smooth-target differential
up to a canonical isomorphism of source complexes. -/
theorem smoothTargetRelativeDifferential_pullback_along_square
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    {X' S' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X') (hS' : IsAlgebraicStack S')
    (f' : St X' ⟶ St S') (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    (k : St S' ⟶ St S) (g : St X' ⟶ St X)
    (q : g ≫ f ≅ f' ≫ k)
    (h' : St S' ⟶ St (schemeStack B)) (βh : k ≫ h ≅ h')
    (e' : (g ≫ F) ≫ StMap p ≅ f' ≫ h')
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y])))]
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X])))]
    [locX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X'])))] :
    let pStack : St (schemeStack Y) ⟶ St (schemeStack B) := StMap p
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism pStack hB hY).structureMap).1
    let J := @dmStackDerivedPullback X X' g hX hX' locX locX'
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
    let c := (@RelativeDmCotangentDescent X S X' S' hX hX' hS hS' f f' g k q A A' locX locX').val
    let d := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S
      hX hS f hf a h F e locY locX).val
    let d' := (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X' S'
      hX' hS' f' hf' a' h' (g ≫ F) e' locY locX').val
    ∃ ι : (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X']))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism (g ≫ F) hY hX')).obj Ω) ≅
        J.obj ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X]))) 0).obj
          ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω)),
      ι.hom ≫ (J.map d ≫ c) = d' := by
  intro pStack Ω J A A' c d d'
  let e_nat : (g ≫ F) ≫ pStack ≅ f' ≫ (k ≫ h) :=
    letI : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom) := by
      dsimp [CategoryTheory.Bicategory.rightAdjointSquare.hcomp]
      infer_instance
    asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp e.hom q.hom)
  have hnat := smoothTargetRelativeDifferential_naturality p hY hB b hX hS f hf a h F e
    hX' hS' f' hf' a' k g q
  have hcongr : (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X' S'
      hX' hS' f' hf' a' (k ≫ h) (g ≫ F) e_nat locY locX').val = d' :=
    smoothTargetRelativeDifferential_congr_h p hY hB b hX' hS' f' hf' a' (k ≫ h) h' βh
      (g ≫ F) e_nat e'
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
  let β' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (g ≫ F) hY hX') 0 Ω
  have _ : IsIso β := ((smoothEtaleCotangentComparison p hY hB).2.2 hX F).1
  have _ : IsIso β' := ((smoothEtaleCotangentComparison p hY hB).2.2 hX' (g ≫ F)).1
  let γ := (@dmDerivedPullbackCompIso (schemeStack Y) X X' F g hY hX hX' locY locX locX').app
    ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (Ring[schemeStack Y]))) 0).obj Ω)
  refine ⟨(asIso β').symm ≪≫ γ ≪≫ J.mapIso (asIso β), ?_⟩
  apply (cancel_epi β').mp
  rw [← hcongr]
  have h1 : β' ≫ ((asIso β').symm ≪≫ γ ≪≫ J.mapIso (asIso β)).hom ≫ J.map d ≫ c =
      γ.hom ≫ J.map (β ≫ d) ≫ c := by
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom,
      Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]
  exact h1.trans hnat.symm

end HodgeAtoms.Stack
