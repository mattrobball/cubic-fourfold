module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import Mathlib.AlgebraicGeometry.Sites.Etale

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism after composing with a fibrewise fully faithful strong transformation
lifts to an isomorphism before composing. -/
theorem exists_iso_lift_of_fibrewiseFF {A B C : SchPseudofunctor.{u}} (π : A ⟶ B)
    (hff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((π.app b).toFunctor).Full ∧ ((π.app b).toFunctor).Faithful)
    {F G : C ⟶ A} (ηiso : F ≫ π ≅ G ≫ π) : ∃ η' : F ≅ G, η'.hom ▷ π = ηiso.hom := by
  let modAppIso : ∀ {U W : C ⟶ B} (e : U ≅ W)
      (b : LocallyDiscrete Scheme.{u}ᵒᵖ), U.app b ≅ W.app b := fun e b =>
    ⟨e.hom.as.app b, e.inv.as.app b,
      congrArg (fun m ↦ m.as.app b) e.hom_inv_id,
      congrArg (fun m ↦ m.as.app b) e.inv_hom_id⟩
  let appIso : ∀ b, F.app b ≅ G.app b := fun b =>
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun k ↦
        letI := (hff b).1
        letI := (hff b).2
        Functor.preimageIso (π.app b).toFunctor
          ((Cat.Hom.toNatIso (modAppIso ηiso b)).app k))
      (by
        intro k₁ k₂ f
        let _ := (hff b).1
        let _ := (hff b).2
        apply (π.app b).toFunctor.map_injective
        erw [(π.app b).toFunctor.map_comp, (π.app b).toFunctor.map_comp,
          Functor.preimageIso_hom, Functor.preimageIso_hom,
          Functor.map_preimage, Functor.map_preimage]
        exact (Cat.Hom.toNatIso (modAppIso ηiso b)).hom.naturality f))
  refine ⟨Pseudofunctor.StrongTrans.isoMk appIso (by
    intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext k
    let _ := (hff b).1
    let _ := (hff b).2
    let _ := (hff a).1
    let _ := (hff a).2
    apply (π.app b).toFunctor.map_injective
    have hnat := congrArg (fun t ↦ t.toNatTrans.app k) (ηiso.hom.as.naturality f)
    erw [(π.app b).toFunctor.map_comp, (π.app b).toFunctor.map_comp]
    have hL : (π.app b).toFunctor.map
        ((appIso b).hom.toNatTrans.app ((C.map f).toFunctor.obj k)) =
        (ηiso.hom.as.app b).toNatTrans.app ((C.map f).toFunctor.obj k) :=
      Functor.map_preimage (π.app b).toFunctor _
    have hR : (π.app b).toFunctor.map
        (((A.map f).toFunctor.map ((appIso a).hom.toNatTrans.app k))) =
        (π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) ≫
          (B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k) ≫
          (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k) := by
      have hnatπ := (π.naturality f).hom.toNatTrans.naturality
        ((appIso a).hom.toNatTrans.app k)
      have hpre : (π.app a).toFunctor.map ((appIso a).hom.toNatTrans.app k) =
          (ηiso.hom.as.app a).toNatTrans.app k :=
        Functor.map_preimage (π.app a).toFunctor _
      change (π.app b).toFunctor.map
            (((A.map f).toFunctor.map ((appIso a).hom.toNatTrans.app k))) ≫
            (π.naturality f).hom.toNatTrans.app ((G.app a).toFunctor.obj k) =
          (π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) ≫
            (B.map f).toFunctor.map ((π.app a).toFunctor.map ((appIso a).hom.toNatTrans.app k))
        at hnatπ
      rw [hpre] at hnatπ
      calc (π.app b).toFunctor.map
            (((A.map f).toFunctor.map ((appIso a).hom.toNatTrans.app k)))
          = ((π.app b).toFunctor.map
              (((A.map f).toFunctor.map ((appIso a).hom.toNatTrans.app k))) ≫
              (π.naturality f).hom.toNatTrans.app ((G.app a).toFunctor.obj k)) ≫
            (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k) := by
            rw [Category.assoc,
              Cat.Hom.hom_inv_id_toNatTrans_app (π.naturality f)
                ((G.app a).toFunctor.obj k)]
            exact (Category.comp_id _).symm
        _ = ((π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) ≫
              (B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k)) ≫
            (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k) := by
            rw [hnatπ]
        _ = (π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) ≫
              (B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k) ≫
              (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k) := by
            rw [Category.assoc]
    change (π.app b).toFunctor.map
          ((appIso b).hom.toNatTrans.app ((C.map f).toFunctor.obj k)) ≫
        (π.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) =
      (π.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) ≫
        (π.app b).toFunctor.map
          (((A.map f).toFunctor.map ((appIso a).hom.toNatTrans.app k)))
    rw [hL, hR]
    have hGπ : (π.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) =
        ((G ≫ π).naturality f).hom.toNatTrans.app k ≫
          (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k) := by
      have hcomp : ((G ≫ π).naturality f).hom.toNatTrans.app k =
          (π.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) ≫
            (π.naturality f).hom.toNatTrans.app ((G.app a).toFunctor.obj k) := by
        change ((Pseudofunctor.StrongTrans.vcomp G π).naturality f).hom.toNatTrans.app k = _
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        simp
      have hcongr := congrArg
        (fun ψ ↦ ψ ≫ (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k))
        hcomp
      simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]
        at hcongr
      exact (Category.comp_id _).symm.trans hcongr.symm
    have hFπ : (π.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) =
        ((F ≫ π).naturality f).hom.toNatTrans.app k ≫
          (π.naturality f).inv.toNatTrans.app ((F.app a).toFunctor.obj k) := by
      have hcomp : ((F ≫ π).naturality f).hom.toNatTrans.app k =
          (π.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) ≫
            (π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) := by
        change ((Pseudofunctor.StrongTrans.vcomp F π).naturality f).hom.toNatTrans.app k = _
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        simp
      have hcongr := congrArg
        (fun ψ ↦ ψ ≫ (π.naturality f).inv.toNatTrans.app ((F.app a).toFunctor.obj k))
        hcomp
      simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]
        at hcongr
      exact (Category.comp_id _).symm.trans hcongr.symm
    rw [hGπ, hFπ]
    rw [Category.assoc (((F ≫ π).naturality f).hom.toNatTrans.app k)
      ((π.naturality f).inv.toNatTrans.app ((F.app a).toFunctor.obj k))
      ((π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k) ≫
        (B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k) ≫
        (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k)),
      ← Category.assoc ((π.naturality f).inv.toNatTrans.app ((F.app a).toFunctor.obj k))
        ((π.naturality f).hom.toNatTrans.app ((F.app a).toFunctor.obj k))
        ((B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k) ≫
          (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k)),
      Cat.Hom.inv_hom_id_toNatTrans_app (π.naturality f) ((F.app a).toFunctor.obj k),
      Category.id_comp]
    simp only [← Category.assoc]
    change (ηiso.hom.as.app b).toNatTrans.app ((C.map f).toFunctor.obj k) ≫
        ((G ≫ π).naturality f).hom.toNatTrans.app k =
      ((F ≫ π).naturality f).hom.toNatTrans.app k ≫
        (B.map f).toFunctor.map ((ηiso.hom.as.app a).toNatTrans.app k) at hnat
    exact congrArg
      (fun ψ ↦ ψ ≫ (π.naturality f).inv.toNatTrans.app ((G.app a).toFunctor.obj k))
      hnat), ?_⟩
  ext b k
  let _ := (hff b).1
  let _ := (hff b).2
  exact Functor.map_preimage (π.app b).toFunctor _

end HodgeAtoms.IntrinsicConeDescent
