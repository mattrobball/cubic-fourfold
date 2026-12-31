module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackExtendScalarsModel
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import StacksFrontier.Algebra.Category.ModuleCat.NoncommExtendScalars
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.NoncommBaseChange
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The unit used in pulling back rational sections is natural in the module sheaf: applying
the inverse-image map of a module morphism and then the unit for the codomain equals applying
the unit for the domain and then the underlying map of the module pullback of the morphism. -/
theorem rationalSectionPullbackUnit_natural
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
    (θ : F ⟶ G) :
    ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf _).map
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y).hom).map θ)))).hom ≫
      rationalSectionPullbackUnit φ hX hY G =
    rationalSectionPullbackUnit φ hX hY F ≫
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
        (((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison X).inv).map
          ((CategoryTheory.Sheaf.modulePullback
            (structureSheafCommRing Y.toSchPseudofunctor)
            (structureSheafCommRing X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism φ hY hX)).map
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y).hom).map θ))).val))
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) := by
  simp only [rationalSectionPullbackUnit]
  set α := (sheafCompose (etaleTopology X.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map (inducedEtaleRingedToposMorphism φ hY hX).structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology X.toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) with hαdef
  set MF := (Sheaf.moduleInverseImage (inducedEtaleRingedToposMorphism φ hY hX).geometric
      (structureSheafCommRing Y.toSchPseudofunctor)).obj
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).obj F) with hMFdef
  set MG := (Sheaf.moduleInverseImage (inducedEtaleRingedToposMorphism φ hY hX).geometric
      (structureSheafCommRing Y.toSchPseudofunctor)).obj
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).obj G) with hMGdef
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := etaleTopology X.toSchPseudofunctor)
    (K := etaleTopology X.toSchPseudofunctor) α).isRightAdjoint
  set ηF := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.app MF with hηFdef
  set ηG := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.app MG with hηGdef
  set mθ : MF ⟶ MG := (Sheaf.moduleInverseImage (inducedEtaleRingedToposMorphism φ hY hX).geometric
      (structureSheafCommRing Y.toSchPseudofunctor)).map
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).map θ) with hmθdef
  have hnat : mθ ≫ ηG =
      ηF ≫ (SheafOfModules.pushforward α).map ((SheafOfModules.pullback α).map mθ) := by
    have h := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.naturality mθ
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
    exact h
  have hmorph : ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf _).map
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Y).hom).map θ)))).hom =
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map mθ.val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) := by
    ext W x
    rfl
  have hθX : ∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (x : (((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).obj
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism φ hY hX)).obj
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).hom).obj F))).val.presheaf.obj W)),
      ((((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).inv).map
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism φ hY hX)).map
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).hom).map θ)))).val.app W).hom x =
      (((SheafOfModules.pullback α).map mθ).val.app W).hom x := fun W x => rfl
  have hpush : ∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (x : ((SheafOfModules.pullback α).obj MF).val.presheaf.obj W),
      (((SheafOfModules.pushforward α).map
        ((SheafOfModules.pullback α).map mθ)).val.app W).hom x =
      (((SheafOfModules.pullback α).map mθ).val.app W).hom x := fun W x => rfl
  have hnatApp : ∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (x : MF.val.presheaf.obj W),
      (ηG.val.app W).hom ((mθ.val.app W).hom x) =
      (((SheafOfModules.pushforward α).map
        ((SheafOfModules.pullback α).map mθ)).val.app W).hom
        ((ηF.val.app W).hom x) := by
    intro W x
    have h2 := congrArg (fun f : MF ⟶ (SheafOfModules.pushforward α).obj
      ((SheafOfModules.pullback α).obj MG) => f.val) hnat
    exact ConcreteCategory.congr_hom (congrArg (fun f : MF.val ⟶
      ((SheafOfModules.pushforward α).obj ((SheafOfModules.pullback α).obj MG)).val =>
      f.app W) h2) x
  rw [hmorph]
  ext W x
  change (ηG.val.app W).hom ((mθ.val.app W).hom x) =
    ((((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).inv).map
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hY hX)).map
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).hom).map θ))).val.app W).hom
      ((ηF.val.app W).hom x))
  refine (hnatApp W x).trans ?_
  refine (hpush W _).trans ?_
  exact (hθX W _).symm

/-- The extension-of-scalars unit of the rational-section pullback is injective at an étale
object `W` of `X` when the structure map of the induced ringed-topos morphism is bijective
at every étale object over `W`. -/
theorem rationalSectionPullbackUnit_app_injective_at_of_structureMap_bijective
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (Wc : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hα : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : Z ⟶ Wc),
      Function.Bijective
        (((inducedEtaleRingedToposMorphism φ hY hX).structureMap).hom.app (op Z)).hom) :
    Function.Injective ((rationalSectionPullbackUnit φ hX hY L).app (op Wc)) := by
  simp only [rationalSectionPullbackUnit]
  set ρ := inducedEtaleRingedToposMorphism φ hY hX with hρdef
  set α := (sheafCompose (etaleTopology X.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map ρ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology X.toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) with hαdef
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := etaleTopology X.toSchPseudofunctor)
    (K := etaleTopology X.toSchPseudofunctor) α).isRightAdjoint
  set MF := (Sheaf.moduleInverseImage ρ.geometric
      (structureSheafCommRing Y.toSchPseudofunctor)).obj
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L) with hMFdef
  set η := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.app MF with hηdef
  -- The ring map `α` at an object is the structure map at that object, as a function.
  have hαapp : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (x : ↥(((Sheaf.ringedInverseImage ρ.geometric).obj
        (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op Z))),
      (α.hom.app (op Z)).hom x = (ρ.structureMap.hom.app (op Z)).hom x := by
    intro Z x
    rfl
  intro x y hxy
  -- Transport the equality through the unit formula for extension of scalars.
  have hunit := Stacks.SheafOfModules.unit_comp_map_pullbackIsoExtendScalars_hom_app
    α (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj) α.hom (by rfl) MF
  have h2 : ∀ x : MF.val.presheaf.obj (op Wc),
      (((Stacks.SheafOfModules.pullbackIsoExtendScalars α
        (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj) α.hom (by rfl)).hom.app MF).val.app (op Wc)).hom
        ((η.val.app (op Wc)).hom x) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj)).unit.app
        ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val)).app (op Wc))
        ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) x) := by
    intro x
    have h := ConcreteCategory.congr_hom (congrArg (fun f : MF.val ⟶ _ => f.app (op Wc)) hunit) x
    exact h
  have hxy' : (η.val.app (op Wc)).hom x = (η.val.app (op Wc)).hom y := hxy
  have hEq : (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj)).unit.app
        ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val)).app (op Wc))
        ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) x) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj)).unit.app
        ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val)).app (op Wc))
        ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) y) := by
    rw [← h2 x, ← h2 y, hxy']
  haveI : CategoryTheory.Presheaf.IsLocallyInjective (etaleTopology X.toSchPseudofunctor)
      ((PresheafOfModules.toPresheaf _).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj)).unit.app
          ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val))) :=
    inferInstanceAs (CategoryTheory.Presheaf.IsLocallyInjective (etaleTopology X.toSchPseudofunctor)
      (CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
        ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val).presheaf))
  have hSieve : CategoryTheory.Presheaf.equalizerSieve
        ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) x)
        ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) y) ∈
      (etaleTopology X.toSchPseudofunctor) Wc :=
    CategoryTheory.Presheaf.equalizerSieve_mem _
      ((PresheafOfModules.toPresheaf _).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj)).unit.app
          ((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val))) _ _ hEq
  refine Sheaf.isSeparated ⟨MF.val.presheaf, MF.isSheaf⟩ Wc _ hSieve x y (fun Z f hf => ?_)
  -- The restrictions of the extension-of-scalars units agree over `Z`, by the sieve.
  have hf' := hf
  have hnatx : (((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val).presheaf.map f.op).hom
      ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) x) =
      (((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z))
        ((MF.val.presheaf.map f.op).hom x) := by
    exact (PresheafOfModules.naturality_apply
      ((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val) f.op x).symm
  have hnaty : (((Stacks.NoncommChangeOfRings.Presheaf.extendScalars.{u + 1} α.hom).obj MF.val).presheaf.map f.op).hom
      ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Wc)) y) =
      (((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z))
        ((MF.val.presheaf.map f.op).hom y) := by
    exact (PresheafOfModules.naturality_apply
      ((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val) f.op y).symm
  have hextZ : (((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z))
        ((MF.val.presheaf.map f.op).hom x) =
      (((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z))
        ((MF.val.presheaf.map f.op).hom y) := by
    rw [← hnatx, ← hnaty]
    exact hf'
  -- The ring map at `Z` is bijective, being the structure map there.
  have hbijZ : Function.Bijective (α.hom.app (op Z)).hom := by
    have hfun : (⇑(α.hom.app (op Z)).hom) = ⇑(ρ.structureMap.hom.app (op Z)).hom :=
      funext fun x => hαapp Z x
    rw [hfun]
    exact hα Z f
  let eα : ↥((ringCatSheaf ((Sheaf.ringedInverseImage ρ.geometric).obj
      (structureSheafCommRing Y.toSchPseudofunctor))).obj.obj (op Z)) ≃+*
      ↥((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z)) :=
    RingEquiv.ofBijective (α.hom.app (op Z)).hom hbijZ
  letI : Module ↥((((𝟭 (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj.obj (op Z))
      (MF.val.obj (op Z)) :=
    Module.compHom _ eα.symm.toRingHom
  let g0 : (MF.val.obj (op Z)) →ₛₗ[(α.hom.app (op Z)).hom]
      (ModuleCat.of ↥((((𝟭 (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj.obj (op Z)) (MF.val.obj (op Z))) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a m
        show a • m = eα.symm.toRingHom ((α.hom.app (op Z)).hom a) • m
        rw [show eα.symm.toRingHom ((α.hom.app (op Z)).hom a) = a from eα.symm_apply_apply a] }
  let idMap : MF.val.obj (op Z) ⟶ (ModuleCat.restrictScalars.{u + 1} (α.hom.app (op Z)).hom).obj
      (ModuleCat.of ↥((((𝟭 (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj.obj (op Z)) (MF.val.obj (op Z))) :=
    (ModuleCat.semilinearMapAddEquiv (α.hom.app (op Z)).hom _ _) g0
  let splitZ := (Stacks.NoncommChangeOfRings.homEquiv.{u + 1, u + 1} (α.hom.app (op Z)).hom (MF.val.obj (op Z))
    (ModuleCat.of ↥((((𝟭 (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)).sheafPushforwardContinuous RingCat.{u + 1} (etaleTopology X.toSchPseudofunctor) (etaleTopology X.toSchPseudofunctor)).obj (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj.obj (op Z)) (MF.val.obj (op Z)))).symm idMap
  have hsplit : ∀ m : MF.val.presheaf.obj (op Z),
      splitZ.hom ((((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z)) m) = m := by
    intro m
    have h1 : (((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction.{u + 1} α.hom).unit.app MF.val).app (op Z)) m =
        Stacks.NoncommChangeOfRings.objTmul (α.hom.app (op Z)).hom 1 m :=
      Stacks.NoncommChangeOfRings.extendRestrictScalarsAdj_unit_app_apply.{u + 1} (α.hom.app (op Z)).hom (MF.val.obj (op Z)) m
    rw [h1]
    have h2 := Stacks.NoncommChangeOfRings.homEquiv_symm_apply_objTmul.{u + 1, u + 1} (α.hom.app (op Z)).hom idMap (1 : _) m
    exact h2.trans (by
      rw [one_smul]
      simp only [Stacks.NoncommChangeOfRings.ofRestrict]
      rfl)
  exact (hsplit _).symm.trans ((congrArg (fun t => splitZ.hom t) hextZ).trans (hsplit _))
/-- Unfolding equation for `rationalSectionPullbackUnit`: it is the underlying type-presheaf
morphism of the unit of `SheafOfModules.pullbackPushforwardAdjunction` applied to the module
inverse image of `L`. -/
theorem rationalSectionPullbackUnit_eq
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :
    let ρ := inducedEtaleRingedToposMorphism φ hY hX
    let K := etaleTopology X.toSchPseudofunctor
    let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ρ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
    letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
    let M := (Sheaf.moduleInverseImage ρ.geometric (structureSheafCommRing Y.toSchPseudofunctor)).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)
    rationalSectionPullbackUnit φ hX hY L =
      Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.app M).val)
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) := by
  rfl

end HodgeAtoms.Stack
