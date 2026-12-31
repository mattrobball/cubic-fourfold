module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_module_over_right_adjoint
import Mathlib.CategoryTheory.Sites.CoverLifting
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageAdjunction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardEssentialSurjectivity

public section

open CategoryTheory Opposite
open Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward
open Stacks.Sheaves.RingedToposModules Stacks.Sheaves.PushforwardEssentialImage

namespace HodgeAtoms.Stack

universe w r v

private noncomputable def restrictScalarsIdIso {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} (R : Sheaf K RingCat.{w}) :
    SheafOfModules.restrictScalars.{w} (𝟙 R) ≅ 𝟭 (SheafOfModules.{w} R) :=
  NatIso.ofComponents
    (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U =>
          { hom := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars (𝟙 R)).obj M).val.obj U)
              (Y := M.val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            inv := ModuleCat.ofHom
              (X := M.val.obj U)
              (Y := ((SheafOfModules.restrictScalars (𝟙 R)).obj M).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            hom_inv_id := rfl
            inv_hom_id := rfl })
        (fun _ _ _ => rfl)))
    (fun _ => rfl)

private noncomputable def restrictScalarsCompIso {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R₁ R₂ R₃ : Sheaf K RingCat.{w}}
    (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) :
    SheafOfModules.restrictScalars.{w} g ⋙ SheafOfModules.restrictScalars.{w} f ≅
      SheafOfModules.restrictScalars.{w} (f ≫ g) :=
  NatIso.ofComponents
    (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun U =>
          { hom := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars f).obj
                ((SheafOfModules.restrictScalars g).obj M)).val.obj U)
              (Y := ((SheafOfModules.restrictScalars (f ≫ g)).obj M).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            inv := ModuleCat.ofHom
              (X := ((SheafOfModules.restrictScalars (f ≫ g)).obj M).val.obj U)
              (Y := ((SheafOfModules.restrictScalars f).obj
                ((SheafOfModules.restrictScalars g).obj M)).val.obj U)
              { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            hom_inv_id := rfl
            inv_hom_id := rfl })
        (fun _ _ _ => rfl)))
    (fun _ => rfl)

private noncomputable def restrictScalarsEquiv {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R₁ R₂ : Sheaf K RingCat.{w}} (e : R₁ ≅ R₂) :
    SheafOfModules.{w} R₂ ≌ SheafOfModules.{w} R₁ :=
  CategoryTheory.Equivalence.mk
    (SheafOfModules.restrictScalars.{w} e.hom)
    (SheafOfModules.restrictScalars.{w} e.inv)
    ((restrictScalarsIdIso R₂).symm ≪≫
      eqToIso (congrArg SheafOfModules.restrictScalars.{w} e.inv_hom_id.symm) ≪≫
      (restrictScalarsCompIso e.inv e.hom).symm)
    (restrictScalarsCompIso e.hom e.inv ≪≫
      eqToIso (congrArg SheafOfModules.restrictScalars.{w} e.hom_inv_id) ≪≫
      restrictScalarsIdIso R₁)

private noncomputable def overForgetMorphismOfTopoi {D : Type w} [Category.{w} D]
    (K : GrothendieckTopology D) (X : D) :
    Stacks.MorphismOfTopoi (Sheaf (K.over X) (Type w)) (Sheaf K (Type w)) where
  inverseImage := (Over.forget X).sheafPushforwardContinuous (Type w) (K.over X) K
  pushforward := (Over.forget X).sheafPushforwardCocontinuous (Type w) (K.over X) K
  adj := (Over.forget X).sheafAdjunctionCocontinuous (Type w) (K.over X) K
  preservesFiniteLimits := inferInstance

private noncomputable def overFunctorCanAdj {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} (O : Sheaf K RingCat.{w}) (X : D) :
    SheafOfModules.overFunctor.{w} O X ⊣
      SheafOfModules.restrictScalars.{w}
          (restrictionRingIso (K.over X) K (Over.forget X) O).hom ⋙
        directImageModules (overForgetMorphismOfTopoi K X) O := by
  let f := overForgetMorphismOfTopoi K X
  let rO : inverseImageRingSheaf f O ≅ O.over X :=
    restrictionRingIso (K.over X) K (Over.forget X) O
  let eqO := restrictScalarsEquiv rO
  have hL : inverseImageModules f O ⋙ eqO.inverse ≅ SheafOfModules.overFunctor.{w} O X :=
    Functor.isoWhiskerRight (restrictionModuleIso (K.over X) K (Over.forget X) O) eqO.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.overFunctor.{w} O X) eqO.unitIso.symm ≪≫
      Functor.rightUnitor _
  exact ((inverseImageAdjDirectImageModules f O).comp eqO.symm.toAdjunction).ofNatIsoLeft hL

/-- The single-universe case (site, rings and modules all in universe `w`) of
`sheafModuleOverRightAdjointRestrictScalars`, proved via the StacksFrontier ringed-topos tools.
Kept for a later author: the node's statement on main was generalized to independent universes. -/
private theorem sheafModuleOverRightAdjointRestrictScalars_sameUniverse {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R S : Sheaf K RingCat.{w}} (α : R ⟶ S) (X : D)
    {JR : SheafOfModules.{w} (R.over X) ⥤ SheafOfModules.{w} R}
    {JS : SheafOfModules.{w} (S.over X) ⥤ SheafOfModules.{w} S}
    (adjR : SheafOfModules.overFunctor R X ⊣ JR)
    (adjS : SheafOfModules.overFunctor S X ⊣ JS) :
    Nonempty (SheafOfModules.restrictScalars ((K.overPullback RingCat.{w} X).map α) ⋙ JR ≅
      JS ⋙ SheafOfModules.restrictScalars α) := by
  let f := overForgetMorphismOfTopoi K X
  let rR : inverseImageRingSheaf f R ≅ R.over X :=
    restrictionRingIso (K.over X) K (Over.forget X) R
  let rS : inverseImageRingSheaf f S ≅ S.over X :=
    restrictionRingIso (K.over X) K (Over.forget X) S
  let αX : R.over X ⟶ S.over X := (K.overPullback RingCat.{w} X).map α
  let eJR : JR ≅ SheafOfModules.restrictScalars rR.hom ⋙ directImageModules f R :=
    Adjunction.rightAdjointUniq adjR (overFunctorCanAdj R X)
  let eJS : JS ≅ SheafOfModules.restrictScalars rS.hom ⋙ directImageModules f S :=
    Adjunction.rightAdjointUniq adjS (overFunctorCanAdj S X)
  let φ : inverseImageRingSheaf f R ⟶ inverseImageRingSheaf f S := rR.hom ≫ αX ≫ rS.inv
  let u : pushforwardRingSheaf f (inverseImageRingSheaf f R) ⟶
      pushforwardRingSheaf f (inverseImageRingSheaf f S) :=
    (pushforwardRingFunctor f).map φ
  have hφ_eq : rR.hom ≫ αX = φ ≫ rS.hom := by
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hu_map : (sheafCompose K (forget RingCat.{w})).map u =
      f.pushforward.map ((sheafCompose (K.over X) (forget RingCat.{w})).map φ) := by
    ext U s
    rfl
  have hunit : ringUnit f R ≫ u = α ≫ ringUnit f S := by
    apply (sheafCompose K (forget RingCat.{w})).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      ringSheafMap_ringUnit, ringSheafMap_ringUnit, hu_map]
    have hφ_set : (sheafCompose (K.over X) (forget RingCat.{w})).map φ =
        f.inverseImage.map ((sheafCompose K (forget RingCat.{w})).map α) :=
      Stacks.CategoryTheory.Sheaf.hom_ext_sections fun _ _ => rfl
    rw [hφ_set]
    exact (f.adj.unit.naturality ((sheafCompose K (forget RingCat.{w})).map α)).symm
  have hpfNat :
      pushforwardModulesAlong f (inverseImageRingSheaf f S) u ≅
        SheafOfModules.restrictScalars φ ⋙ pushforwardModuleFunctor f (inverseImageRingSheaf f R) :=
    NatIso.ofComponents
      (fun N => pushforwardModulesAlongObjIso f φ u N hu_map)
      (fun {N₁ N₂} g => SheafOfModules.hom_ext (by
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        ext x
        rfl))
  have hcore :
      SheafOfModules.restrictScalars αX ⋙
          (SheafOfModules.restrictScalars rR.hom ⋙ directImageModules f R) ≅
        (SheafOfModules.restrictScalars rS.hom ⋙ directImageModules f S) ⋙
          SheafOfModules.restrictScalars α :=
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (restrictScalarsCompIso rR.hom αX ≪≫
        eqToIso (congrArg SheafOfModules.restrictScalars hφ_eq) ≪≫
        (restrictScalarsCompIso φ rS.hom).symm)
      (directImageModules f R) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.restrictScalars rS.hom)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hpfNat.symm (SheafOfModules.restrictScalars (ringUnit f R)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (pushforwardModuleFunctor f (inverseImageRingSheaf f S))
          (restrictScalarsCompIso (ringUnit f R) u ≪≫
            eqToIso (congrArg SheafOfModules.restrictScalars hunit) ≪≫
            (restrictScalarsCompIso α (ringUnit f S)).symm) ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerLeft _ eJR ≪≫ hcore ≪≫ Functor.isoWhiskerRight eJS.symm _⟩

/-- The right adjoints to slice restriction commute with restriction of scalars. -/
@[blueprint "sheaf_module_over_right_adjoint_restrict_scalars"]
theorem sheafModuleOverRightAdjointRestrictScalars {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R S : Sheaf K RingCat.{r}} (α : R ⟶ S) (X : D)
    {JR : SheafOfModules.{max w v} (R.over X) ⥤ SheafOfModules.{max w v} R}
    {JS : SheafOfModules.{max w v} (S.over X) ⥤ SheafOfModules.{max w v} S}
    (adjR : SheafOfModules.overFunctor.{max w v} R X ⊣ JR)
    (adjS : SheafOfModules.overFunctor.{max w v} S X ⊣ JS) :
    Nonempty (SheafOfModules.restrictScalars ((K.overPullback RingCat.{r} X).map α) ⋙ JR ≅
      JS ⋙ SheafOfModules.restrictScalars α) := by
  let _ := sheafModuleOverRightAdjoint.{w, r, v} R X
  let _ := sheafModuleOverRightAdjoint.{w, r, v} S X
  obtain ⟨comparison⟩ := overRightAdjointRestrictScalars.{w, r, v} α X
  let eR := Adjunction.rightAdjointUniq adjR
    (Adjunction.ofIsLeftAdjoint (SheafOfModules.overFunctor.{max w v} R X))
  let eS := Adjunction.rightAdjointUniq adjS
    (Adjunction.ofIsLeftAdjoint (SheafOfModules.overFunctor.{max w v} S X))
  exact ⟨Functor.isoWhiskerLeft _ eR ≪≫ comparison ≪≫
    Functor.isoWhiskerRight eS.symm _⟩

end HodgeAtoms.Stack
