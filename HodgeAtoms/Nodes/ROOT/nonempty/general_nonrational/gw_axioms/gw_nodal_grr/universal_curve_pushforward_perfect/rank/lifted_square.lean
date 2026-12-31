module

public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.composition
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_lift_self_equivalence_rho.api

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Reassociate the lifted inclusion of the base and the projection comparison
so the projection square is an isomorphism of parallel strong transformations. -/
theorem exists_liftedProjectionSquare
    {S : Scheme.{0}} {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {U : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {A : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (π : U ⟶ M) (p : U₀ ⟶ M₀.comp catULift.{1})
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp M)
    (iU : U₀ ⟶ (Over.forget S).op.toPseudofunctor.comp A)
    (e : A ⟶ U.comp catULift.{1}) :
    let abs := (Over.forget S).op.toPseudofunctor
    let L := liftStrongTrans.{1} iM
    let X := iU ≫ abs.whiskerLeft (e ≫ liftStrongTrans.{1} π)
    (∃ α : ∀ a, X.app a ≅ (p ≫ L).app a, ∀ {a b} (f : a ⟶ b),
      U₀.map f ◁ (α b).hom ≫ ((p ≫ L).naturality f).hom =
        (X.naturality f).hom ≫ (α a).hom ▷ (abs.comp (M.comp catULift.{1})).map f) →
    ∃ j : M₀.comp catULift.{1} ⟶ abs.comp (M.comp catULift.{1}),
      (∃ γ : ∀ a, j.app a ≅ L.app a, ∀ {a b} (f : a ⟶ b),
        (M₀.comp catULift.{1}).map f ◁ (γ b).hom ≫ (L.naturality f).hom =
          (j.naturality f).hom ≫ (γ a).hom ▷ (abs.comp (M.comp catULift.{1})).map f) ∧
      Nonempty ((iU ≫ abs.whiskerLeft e) ≫ abs.whiskerLeft (liftStrongTrans.{1} π) ≅ p ≫ j) := by
  intro abs L X h
  let α := h.choose
  have hα := fun {a b} (f : a ⟶ b) => h.choose_spec f
  have hc := abs_comp_comp_catULift_eq S M
  let j := cast (congrArg (fun P => M₀.comp catULift.{1} ⟶ P) hc.symm) L
  have hj : HEq L j := (cast_heq _ L).symm
  have hp : HEq (p ≫ L) (p ≫ j) :=
    strongTrans_heq_comp rfl rfl hc.symm (HEq.refl p) hj
  have hγ := strongTrans_of_heq_iso_public (S := S) (M := M)
    (U₀ := M₀.comp catULift.{1}) (X := j) (X' := L) (Y := L) hj ⟨Iso.refl L⟩
  have hδ₀ := strongTrans_of_heq_iso_public (S := S) (M := M)
    (U₀ := U₀) (X := p ≫ j) (X' := p ≫ L) (Y := p ≫ L) hp ⟨Iso.refl (p ≫ L)⟩
  let δ := hδ₀.choose
  have hδ := fun {a b} (f : a ⟶ b) => hδ₀.choose_spec f
  have iso : X ≅ p ≫ j := Pseudofunctor.StrongTrans.isoMk
    (fun a => α a ≪≫ (δ a).symm) (fun {a b} f => by
      have hd : U₀.map f ◁ (δ b).inv ≫ ((p ≫ j).naturality f).hom =
          ((p ≫ L).naturality f).hom ≫ (δ a).inv ▷
            (abs.comp (M.comp catULift.{1})).map f := by
        rw [← cancel_epi (U₀.map f ◁ (δ b).hom), ← Bicategory.whiskerLeft_comp_assoc,
          Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp, ← Category.assoc, hδ,
          Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
          Bicategory.id_whiskerRight, Category.comp_id]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
        Bicategory.comp_whiskerRight, Category.assoc]
      rw [hd, ← Category.assoc, hα, Category.assoc])
  exact ⟨j, hγ, ⟨(α_ iU (abs.whiskerLeft e) (abs.whiskerLeft (liftStrongTrans.{1} π))) ≪≫ Bicategory.whiskerLeftIso iU
    (abs.whiskerLeftComp e (liftStrongTrans.{1} π)).symm ≪≫ iso⟩⟩

end HodgeAtoms.Stack
