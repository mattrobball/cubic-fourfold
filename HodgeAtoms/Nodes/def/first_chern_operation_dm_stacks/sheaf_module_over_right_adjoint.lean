module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w r v uC vC uD vD

/-- Restriction to a slice of a small ringed site admits a right adjoint. -/
@[blueprint "sheaf_module_over_right_adjoint"]
theorem sheafModuleOverRightAdjoint {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} (R : Sheaf K RingCat.{r}) (X : D) :
    (SheafOfModules.overFunctor.{max w v} R X).IsLeftAdjoint :=
  (Stacks.SheafOfModules.pushforwardDirectImageAdjunction.{r, v}
    (Over.forget X) (K.over X) K R).isLeftAdjoint

/-- Direct image of sheaves of modules along a continuous and cocontinuous functor of sites
commutes with restriction of scalars, leaving every entry of a compatible family unchanged. -/
private noncomputable def overFamilyRestrictIso
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsContinuous J K] [f.IsCocontinuous J K]
    {R S : Sheaf K RingCat.{r}} (α : R ⟶ S) :
    SheafOfModules.restrictScalars.{max uC vD v}
          ((f.sheafPushforwardContinuous RingCat.{r} J K).map α) ⋙
        Stacks.SheafOfModules.directImage.{r, v} f J K R ≅
      Stacks.SheafOfModules.directImage.{r, v} f J K S ⋙
        SheafOfModules.restrictScalars.{max uC vD v} α := by
  let αf := (f.sheafPushforwardContinuous RingCat.{r} J K).map α
  let F := SheafOfModules.restrictScalars.{max uC vD v} αf ⋙
    Stacks.SheafOfModules.directImage.{r, v} f J K R
  let G := Stacks.SheafOfModules.directImage.{r, v} f J K S ⋙
    SheafOfModules.restrictScalars.{max uC vD v} α
  let component
      (N : SheafOfModules.{max uC vD v} ((f.sheafPushforwardContinuous RingCat.{r} J K).obj S)) :
      F.obj N ≅ G.obj N := by
    let restricted := (SheafOfModules.restrictScalars.{max uC vD v} αf).obj N
    let families (U : Dᵒᵖ) :
        Stacks.PresheafOfModules.directImageSections.{r, v} f R.obj restricted.val U ≃
          Stacks.PresheafOfModules.directImageSections.{r, v} f S.obj N.val U :=
      { toFun := fun s => ⟨s.val, s.property⟩
        invFun := fun s => ⟨s.val, s.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let linear (U : Dᵒᵖ) : (F.obj N).val.obj U ≃ₗ[R.obj.obj U] (G.obj N).val.obj U :=
      { toEquiv := families U
        map_add' := fun _ _ => rfl
        map_smul' := fun c s => by
          apply Subtype.ext
          funext j
          have naturality :=
            congrArg (fun k : R.obj.obj U ⟶ S.obj.obj (f.op.obj j.right) => k c)
              (α.hom.naturality j.hom)
          change α.hom.app (f.op.obj j.right) (R.obj.map j.hom c) =
            S.obj.map j.hom (α.hom.app U c) at naturality
          let _ : Module (S.obj.obj (f.op.obj j.right)) (N.val.obj j.right) :=
            (N.val.obj j.right).isModule
          let m : N.val.obj j.right := s.val j
          change (α.hom.app (f.op.obj j.right) (R.obj.map j.hom c)) • m =
            (S.obj.map j.hom (α.hom.app U c)) • m
          rw [naturality] }
    refine (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun U => (linear U).toModuleIso) ?_)
    intro U V i
    ext s
    rfl
  exact NatIso.ofComponents component (fun _ => by ext U s; rfl)

/-- The chosen right adjoints to slice restriction commute with restriction of scalars. -/
theorem overRightAdjointRestrictScalars {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R S : Sheaf K RingCat.{r}} (α : R ⟶ S) (X : D) :
    letI := sheafModuleOverRightAdjoint.{w, r, v} R X
    letI := sheafModuleOverRightAdjoint.{w, r, v} S X
    Nonempty (SheafOfModules.restrictScalars ((K.overPullback RingCat.{r} X).map α) ⋙
        (SheafOfModules.overFunctor.{max w v} R X).rightAdjoint ≅
      (SheafOfModules.overFunctor.{max w v} S X).rightAdjoint ⋙
        SheafOfModules.restrictScalars α) := by
  let _ := sheafModuleOverRightAdjoint.{w, r, v} R X
  let _ := sheafModuleOverRightAdjoint.{w, r, v} S X
  let comparison := overFamilyRestrictIso.{r, v} (Over.forget X) (K.over X) K α
  let chosenR := Adjunction.rightAdjointUniq
    (Adjunction.ofIsLeftAdjoint (SheafOfModules.overFunctor.{max w v} R X))
    (Stacks.SheafOfModules.pushforwardDirectImageAdjunction.{r, v}
      (Over.forget X) (K.over X) K R)
  let chosenS := Adjunction.rightAdjointUniq
    (Adjunction.ofIsLeftAdjoint (SheafOfModules.overFunctor.{max w v} S X))
    (Stacks.SheafOfModules.pushforwardDirectImageAdjunction.{r, v}
      (Over.forget X) (K.over X) K S)
  exact ⟨Functor.isoWhiskerLeft _ chosenR ≪≫ comparison ≪≫
    Functor.isoWhiskerRight chosenS.symm _⟩

/-- Extension of scalars retains its universal property on a slice, with the
restriction of the original unit as the universal arrow. -/
theorem bijective_over_restrictScalars_unit {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} {R S : Sheaf K RingCat.{r}} (α : R ⟶ S) (X : D)
    {L : SheafOfModules.{max w v} R ⥤ SheafOfModules.{max w v} S}
    (adj : L ⊣ SheafOfModules.restrictScalars α)
    (M : SheafOfModules.{max w v} R) (N : SheafOfModules.{max w v} (S.over X)) :
    Function.Bijective (fun g : (L.obj M).over X ⟶ N =>
      (adj.unit.app M).over X ≫
        (SheafOfModules.restrictScalars ((K.overPullback RingCat.{r} X).map α)).map g) := by
  let B := SheafOfModules.restrictScalars.{max w v} ((K.overPullback RingCat.{r} X).map α)
  let adjR := Stacks.SheafOfModules.pushforwardDirectImageAdjunction.{r, v}
    (Over.forget X) (K.over X) K R
  let adjS := Stacks.SheafOfModules.pushforwardDirectImageAdjunction.{r, v}
    (Over.forget X) (K.over X) K S
  let eS : ((L.obj M).over X ⟶ N) ≃
      (L.obj M ⟶
        (Stacks.SheafOfModules.directImage.{r, v} (Over.forget X) (K.over X) K S).obj N) :=
    adjS.homEquiv (L.obj M) N
  let eR : (M.over X ⟶ B.obj N) ≃
      (M ⟶
        (Stacks.SheafOfModules.directImage.{r, v} (Over.forget X) (K.over X) K R).obj (B.obj N)) :=
    adjR.homEquiv M (B.obj N)
  let c := (overFamilyRestrictIso.{r, v} (Over.forget X) (K.over X) K α).app N
  let e := ((eS.trans (adj.homEquiv M _)).trans
    ((Iso.refl M).homCongr c.symm)).trans eR.symm
  have he : (fun g : (L.obj M).over X ⟶ N =>
      (adj.unit.app M).over X ≫ B.map g) = ⇑e := by
    funext g
    have h : e g = (adj.unit.app M).over X ≫ B.map (eS.symm (eS g)) := by
      change eR.symm (𝟙 M ≫ adj.homEquiv M _ (eS g) ≫ c.inv) = _
      rw [Category.id_comp, adj.homEquiv_unit]
      ext V m
      rfl
    rw [h]
    exact congrArg (fun f => (adj.unit.app M).over X ≫ B.map f) (eS.symm_apply_apply g).symm
  rw [he]
  exact e.bijective

end HodgeAtoms.Stack
