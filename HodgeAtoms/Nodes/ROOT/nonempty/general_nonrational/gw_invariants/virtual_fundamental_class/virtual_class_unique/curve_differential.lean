module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.smooth_target_differential_change
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false

/-- Combine the comparison at a fixed source with pullback naturality,
cancelling the two derived-to-ordinary comparison maps. -/
theorem differentialTransport_of_naturality
    {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    {A B : C} {X Y Z W : D}
    (d : A ⟶ B) (d₀ : X ⟶ W) (d₁ : Y ⟶ W) (l : T.obj B ⟶ W)
    (a : X ≅ Y) (b : Z ⟶ Y) [IsIso b]
    {A₀ : C} (c : A₀ ⟶ A) [IsIso c] (γ : Z ≅ T.obj A₀)
    (ha : a.hom ≫ d₁ = d₀) (hn : b ≫ d₁ = γ.hom ≫ T.map (c ≫ d) ≫ l) :
    ∃ v : X ≅ T.obj A, v.hom ≫ T.map d ≫ l = d₀ := by
  refine ⟨a ≪≫ (asIso b).symm ≪≫ γ ≪≫ T.mapIso (asIso c), ?_⟩
  rw [← ha, Iso.trans_hom, Category.assoc]
  refine congrArg (a.hom ≫ ·) ?_
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  apply (Iso.inv_comp_eq (asIso b)).mpr
  rw [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, asIso_hom, hn, Functor.map_comp,
    Category.assoc, Category.assoc]

/-- Transport the smooth-target differential between different source curves.
The target atlases, source atlases and base maps may all vary. -/
theorem smoothTargetRelativeDifferential_change_curve
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hp : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b b' : SmoothAtlas (St (schemeStack B)))
    {X X' S S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (f' : St X' ⟶ St S') (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (a : SmoothAtlas (St S)) (a' : SmoothAtlas (St S'))
    (h : St S ⟶ St (schemeStack B)) (F : St X ⟶ St (schemeStack Y))
    (h' : St S' ⟶ St (schemeStack B)) (F' : St X' ⟶ St (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h) (e' : F' ≫ StMap p ≅ f' ≫ h')
    (θ : St X ⟶ St X') (g : St S ⟶ St S') (w : θ ≫ f' ≅ f ≫ g)
    (top : F ≅ θ ≫ F') (bottom : h ≅ g ≫ h')
    [locY : HasDerivedCategory.{u+1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u+1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
    [locX' : HasDerivedCategory.{u+1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X')))] :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (StMap p) hB hY).structureMap).1
    let C := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let C' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f') hX' hS' a'
    let T := @dmStackDerivedPullback X' X θ hX' hX locX' locX
    let d' := (@smoothTargetRelativeDifferential Y B p hp hY hB b' X' S' hX' hS' f' hf' a' h' F' e' locY locX').val
    let l := (@RelativeDmCotangentDescent X' S' X S hX' hX hS' hS f' f θ g w C' C locX' locX).val
    let d := (@smoothTargetRelativeDifferential Y B p hp hY hB b X S hX hS f hf a h F e locY locX).val
    ∃ v : (Arrow.mk d).left ≅ T.obj (Arrow.mk d').left,
      v.hom ≫ T.map d' ≫ l =
        d := by

  have hb : h = g ≫ h' := hom_schemeStack_eq_of_iso bottom
  subst h
  intro Ω C C' T d' l d
  let ep : (θ ≫ F') ≫ StMap p ≅ f ≫ g ≫ h' :=
    letI : IsIso (Bicategory.rightAdjointSquare.hcomp e'.hom w.hom) := by
      dsimp [Bicategory.rightAdjointSquare.hcomp]
      infer_instance
    asIso (Bicategory.rightAdjointSquare.hcomp e'.hom w.hom)
  let D := (smoothTargetRelativeDifferential p hY hB b' hX hS f hf a (g ≫ h') (θ ≫ F') ep).val
  let α := (DerivedCategory.singleFunctor
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) 0).mapIso
      ((CategoryTheory.Sheaf.modulePullbackTwoIso (etaleRingedToposTwoCellIso hY hX top)).app Ω)
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F' hY hX') 0 Ω
  let β₀ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism (θ ≫ F') hY hX) 0 Ω
  let γ := (dmDerivedPullbackCompIso F' θ hY hX' hX).app ((DerivedCategory.singleFunctor _ 0).obj Ω)
  have : IsIso β := ((smoothEtaleCotangentComparison p hY hB).2.2 hX' F').1
  have : IsIso β₀ := ((smoothEtaleCotangentComparison p hY hB).2.2 hX (θ ≫ F')).1
  have hc := smoothTargetRelativeDifferential_change p hY hB b b' hX hS f hf a a
    (g ≫ h') F (θ ≫ F') e ep top
  have ha : α.hom ≫ D = d := hc.trans
    ((congrArg (d ≫ ·) (dmCotangentIdentitySquareIso_self hX hS f C)).trans (Category.comp_id d))
  exact differentialTransport_of_naturality T d' d D l α β₀ β γ ha
    (smoothTargetRelativeDifferential_naturality p hY hB b' hX' hS' f' hf' a' h' F' e'
      hX hS f hf a g θ w)

end HodgeAtoms.Stack
