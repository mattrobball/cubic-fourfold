module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_comp_components
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Isomorphisms between composites with an equivalence descend uniquely along
that equivalence. Here we record existence with the prescribed hom. -/
theorem whiskerLeftIso_preimage {B : Type*} [Bicategory B] {a b c : B}
    (e : Bicategory.Equivalence a b) (f g : b ⟶ c) (θ : e.hom ≫ f ≅ e.hom ≫ g) :
    ∃ δ : f ≅ g, e.hom ◁ δ.hom = θ.hom := by
  let E := CategoryTheory.Equivalence.mk (Bicategory.precomp c e.hom)
    (Bicategory.precomp c e.inv)
    (NatIso.ofComponents (fun x => (λ_ x).symm ≪≫ whiskerRightIso e.counit.symm x ≪≫
      α_ e.inv e.hom x) (fun {x y} u => by
        change u ≫ (λ_ y).inv ≫ e.counit.inv ▷ y ≫ (α_ e.inv e.hom y).hom =
          ((λ_ x).inv ≫ e.counit.inv ▷ x ≫ (α_ e.inv e.hom x).hom) ≫ e.inv ◁ e.hom ◁ u
        simp only [Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]))
    (NatIso.ofComponents (fun x => (α_ e.hom e.inv x).symm ≪≫
      whiskerRightIso e.unit.symm x ≪≫ λ_ x) (fun {x y} u => by
        change (e.hom ◁ e.inv ◁ u) ≫ (α_ e.hom e.inv y).inv ≫ e.unit.inv ▷ y ≫ (λ_ y).hom =
          ((α_ e.hom e.inv x).inv ≫ e.unit.inv ▷ x ≫ (λ_ x).hom) ≫ u
        simp only [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]))
  exact ⟨E.functor.preimageIso θ, E.functor.map_preimage θ.hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- An invertible modification between composites of lifted strong transformations
descends to the small hom universe, preserving its components. -/
theorem liftStrongTrans_vcomp_descend
    {A B C D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (t : A ⟶ B) (l : A ⟶ C) (r : B ⟶ D) (d : C ⟶ D)
    (comm_lift : liftStrongTrans.{1} t ≫ liftStrongTrans.{1} r ≅
      liftStrongTrans.{1} l ≫ liftStrongTrans.{1} d) :
    ∃ comm : t ≫ r ≅ l ≫ d, ∀ (b : LocallyDiscrete Scheme.{0}ᵒᵖ) (a : A.obj b),
      (comm.hom.as.app b).toNatTrans.app a =
        ((comm_lift.hom.as.app b).toNatTrans.app a).down := by
  obtain ⟨evL, hevL⟩ := liftStrongTrans_vcomp_components.{1} t r
  obtain ⟨evR, hevR⟩ := liftStrongTrans_vcomp_components.{1} l d
  let comm_lift' : liftStrongTrans.{1} (t ≫ r) ≅ liftStrongTrans.{1} (l ≫ d) :=
    evL ≪≫ comm_lift ≪≫ evR.symm
  let commApp (b : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      ((t ≫ r).app b) ≅ ((l ≫ d).app b) :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun a =>
        { hom := ((comm_lift'.hom.as.app b).toNatTrans.app a).down
          inv := ((comm_lift'.inv.as.app b).toNatTrans.app a).down
          hom_inv_id := by
            have h := congrArg (fun m => ((m.as.app b).toNatTrans.app a).down) comm_lift'.hom_inv_id
            exact h
          inv_hom_id := by
            have h := congrArg (fun m => ((m.as.app b).toNatTrans.app a).down) comm_lift'.inv_hom_id
            exact h })
      (fun {a₁ a₂} (f : a₁ ⟶ a₂) => by
        have h := congrArg ULift.down
          ((comm_lift'.hom.as.app b).toNatTrans.naturality (ULift.up f))
        exact h))
  let comm : t ≫ r ≅ l ≫ d :=
    Pseudofunctor.StrongTrans.isoMk commApp (fun {a b} f => by
      apply Cat.Hom₂.ext
      ext x
      have h := congrArg (fun m => (m.toNatTrans.app x).down) (comm_lift'.hom.as.naturality f)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h ⊢
      rw [catULift_comp_down D b, catULift_comp_down D b,
        liftStrongTrans_naturality_hom_down (l ≫ d) f x,
        liftStrongTrans_naturality_hom_down (t ≫ r) f x] at h
      exact h)
  refine ⟨comm, fun b a => ?_⟩
  change ((comm_lift'.hom.as.app b).toNatTrans.app a).down = _
  apply congrArg ULift.down
  change (evL.hom.as.app b).toNatTrans.app a ≫
    (comm_lift.hom.as.app b).toNatTrans.app a ≫ (evR.inv.as.app b).toNatTrans.app a = _
  rw [(hevL b a).1, (hevR b a).2, Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
