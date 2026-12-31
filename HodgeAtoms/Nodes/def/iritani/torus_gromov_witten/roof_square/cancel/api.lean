module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.lift_strong_trans_iso
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open CategoryTheory.Pseudofunctor
set_option backward.isDefEq.respectTransparency false
universe u v w

/-- The component-preserving form of strongTrans_iso_of_postcomp_iso. -/
theorem strongTrans_postcomp_components
    {B : Type u} [Bicategory B]
    {F G H : B ⥤ᵖ Cat.{v, w}}
    (L : G ⟶ H)
    (hLfull : ∀ a, (L.app a).toFunctor.Full) (hLfaith : ∀ a, (L.app a).toFunctor.Faithful)
    (η θ : F ⟶ G) (e : η ≫ L ≅ θ ≫ L) : ∃ i : η ≅ θ, ∀ (a : B) (Y : F.obj a),
      (L.app a).toFunctor.map ((i.hom.as.app a).toNatTrans.app Y) =
        (e.hom.as.app a).toNatTrans.app Y := by
  let hmk : ∀ a, η.app a ≅ θ.app a := by
    intro a
    haveI := hLfull a
    haveI := hLfaith a
    let fA : ((η ≫ L).app a).toFunctor ≅ ((θ ≫ L).app a).toFunctor :=
      { hom := (e.hom.as.app a).toNatTrans
        inv := (e.inv.as.app a).toNatTrans
        hom_inv_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.hom_inv_id
        inv_hom_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.inv_hom_id }
    have α : (η.app a).toFunctor ⋙ (L.app a).toFunctor ≅
        (θ.app a).toFunctor ⋙ (L.app a).toFunctor := fA
    exact Cat.Hom.isoMk (natIso_of_comp_iso (L.app a).toFunctor α)
  have hmap : ∀ (a : B) (Y : F.obj a),
      (L.app a).toFunctor.map ((hmk a).hom.toNatTrans.app Y) =
        (e.hom.as.app a).toNatTrans.app Y := by
    intro a Y
    haveI := hLfull a
    exact Functor.map_preimage (L.app a).toFunctor ((e.hom.as.app a).toNatTrans.app Y)
  refine ⟨StrongTrans.isoMk hmk ?_, hmap⟩
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  haveI := hLfaith b
  apply (L.app b).toFunctor.map_injective
  have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app X) (e.hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.map_comp]
  rw [hmap b ((F.map f).toFunctor.obj X)]
  rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app] at hnat
  have hΩ := ((L.naturality f).hom.toNatTrans).naturality ((hmk a).hom.toNatTrans.app X)
  have hΩ2 : (L.app b).toFunctor.map ((G.map f).toFunctor.map ((hmk a).hom.toNatTrans.app X)) ≫
      (L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X) =
      (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj X) ≫
        (H.map f).toFunctor.map ((e.hom.as.app a).toNatTrans.app X) := by
    have h := hΩ
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, hmap a X] at h
    exact h
  have hiso : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) :=
    ⟨(L.naturality f).inv.toNatTrans.app ((θ.app a).toFunctor.obj X),
      Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
      Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
  haveI : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) := hiso
  apply (cancel_mono ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X))).mp
  simp only [Category.assoc] at hnat ⊢
  rw [hΩ2]
  exact hnat

/-- Lower a modification of lifted transformations over an arbitrary base,
retaining its components. -/
theorem liftStrongTrans_iso_descend {B : Type*} [Bicategory B]
    {A D : B ⥤ᵖ Cat.{0,1}} (t l : A ⟶ D)
    (comm_lift' : liftStrongTrans.{1} t ≅ liftStrongTrans.{1} l) :
    ∃ comm : t ≅ l, ∀ (b : B) (a : A.obj b),
      (comm.hom.as.app b).toNatTrans.app a =
        ((comm_lift'.hom.as.app b).toNatTrans.app a).down := by
  let commApp (b : B) :
      (t.app b) ≅ (l.app b) :=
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
  let comm : t ≅ l :=
    Pseudofunctor.StrongTrans.isoMk commApp (fun {a b} f => by
      apply Cat.Hom₂.ext
      ext x
      have h := congrArg (fun m => (m.toNatTrans.app x).down) (comm_lift'.hom.as.naturality f)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h ⊢
      rw [catULift_comp_down D b, catULift_comp_down D b,
        liftStrongTrans_naturality_hom_down l f x,
        liftStrongTrans_naturality_hom_down t f x] at h
      exact h)
  exact ⟨comm, fun _ _ => rfl⟩

end HodgeAtoms.Stack
