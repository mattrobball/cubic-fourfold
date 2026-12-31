module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Descent across the hom-universe lift for a lifted absolute section: a strong
transformation between the lifted underlying pseudofunctors of two stacks in groupoids that
is a section of the lift of a morphism descends to a morphism of stacks in groupoids that is a
section of the morphism. -/
@[blueprint "marked_sections_absolute_section_data_descent"]
theorem markedSectionsAbsoluteSectionDataDescent
    (M U : StackInGroupoids.{0}) (π : StackInGroupoids.Hom U M)
    (τ : M.toSchPseudofunctor.comp catULift.{1} ⟶
      U.toSchPseudofunctor.comp catULift.{1})
    (hτ : Nonempty (τ ≫ liftStrongTrans.{1} π ≅
      𝟙 (M.toSchPseudofunctor.comp catULift.{1}))) :
    ∃ σ : StackInGroupoids.Hom M U,
      Nonempty (liftStrongTrans.{1} σ ≅ τ) ∧
        Nonempty (σ ≫ π ≅ 𝟙 M.toSchPseudofunctor) := by
  obtain ⟨hτ⟩ := hτ
  refine ⟨unliftStrongTrans τ, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Pseudofunctor.StrongTrans.isoMk (fun a => liftUnliftStrongTransAppIso τ a)
      (fun {a b} f => liftUnliftStrongTransAppIso_naturality τ f)).symm
  · let eπApp : ∀ a, (unliftStrongTrans (liftStrongTrans.{1} π)).app a ≅ π.app a :=
      fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        refine (unliftStrongTrans_app_map (liftStrongTrans.{1} π) a f).trans ?_
        simp [liftStrongTrans_app, catULift_map_toFunctor, Functor.comp_map,
          ULiftHom.down, ULiftHom.up, ULift.down_up]))
    have hAppπ : ∀ (c : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : (U.toSchPseudofunctor.obj c)), (eπApp c).hom.toNatTrans.app x = 𝟙 _ := by
      intro c x
      rfl
    have eπ : unliftStrongTrans (liftStrongTrans.{1} π) ≅ π :=
      Pseudofunctor.StrongTrans.isoMk eπApp (fun {a b} f => by
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, hAppπ]
        rw [unliftStrongTrans_naturality_hom_app, liftStrongTrans_naturality]
        simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app]
        rw [catULift_mapComp_inv_app, catULift_mapComp_hom_app,
          PrelaxFunctor.map₂Iso_hom, catULift_map₂_app]
        simp [ULiftHom.objDown]
        exact (congrArg ULift.down (@Category.id_comp (ULiftHom.{1} (M.toSchPseudofunctor.obj b)) _ _ _
          (ULift.up ((π.naturality f).hom.toNatTrans.app x)))).symm)
    let eidApp : ∀ a,
        (unliftStrongTrans (𝟙 (M.toSchPseudofunctor.comp catULift.{1}))).app a ≅
          (𝟙 M.toSchPseudofunctor : M.toSchPseudofunctor ⟶ M.toSchPseudofunctor).app a :=
      fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        refine (unliftStrongTrans_app_map _ a f).trans ?_
        rfl))
    have hAppId : ∀ (c : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (x : (M.toSchPseudofunctor.obj c)), (eidApp c).hom.toNatTrans.app x = 𝟙 _ := by
      intro c x
      rfl
    have eid : unliftStrongTrans (𝟙 (M.toSchPseudofunctor.comp catULift.{1})) ≅
        𝟙 M.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.isoMk eidApp (fun {a b} f => by
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, hAppId]
        simp [unliftStrongTrans_naturality_hom_app]
        rfl)
    have h := unliftStrongTransIso hτ
    rw [unliftStrongTrans_vcomp] at h
    exact (whiskerLeftIso (unliftStrongTrans τ) eπ).symm ≪≫ h ≪≫ eid

end HodgeAtoms.Stack
