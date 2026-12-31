module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_lift
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.transfer_action

public noncomputable section
open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u v w w'
variable {C : Type u} [Category.{v} C]
  {F G U V A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

set_option backward.isDefEq.respectTransparency false in
/-- The unit and cocycle for a vertical action in a fully faithful model of the target total category suffice to linearize the original strong transformation, with the specified identifications of the faces. -/
theorem frameModelDescent (q a : F ⟶ A) (g : A ⟶ G) (e : U ⟶ F) (m r b : V ⟶ F)
    (u₀ : e.vcomp q = e.vcomp a) (u₁ : m.vcomp q = r.vcomp q)
    (u₂ : r.vcomp a = b.vcomp q) (u₃ : b.vcomp a = m.vcomp a)
    {B : Type*} [Category* B] (J : G.CoGrothendieck ⥤ B) [J.Full] [J.Faithful]
    (π : B ⥤ C) (hj : J ⋙ π = CoGrothendieck.forget G)
    (L : A.CoGrothendieck ⥤ B) (t : map g ⋙ J ≅ L)
    (ht : ∀ x, ∃ h, π.map (t.hom.app x) = eqToHom h)
    (i : map q ⋙ L ≅ map a ⋙ L)
    (hi : ∀ z, ∃ h, π.map (i.hom.app z) = eqToHom h)
    (unit : ∀ x : U.CoGrothendieck, i.hom.app ((map e).obj x) =
      eqToHom (congrArg (fun k : U ⟶ A => L.obj ((map k).obj x)) u₀))
    (mul : ∀ x : V.CoGrothendieck, i.hom.app ((map m).obj x) =
      eqToHom (congrArg (fun k : V ⟶ A => L.obj ((map k).obj x)) u₁) ≫
      i.hom.app ((map r).obj x) ≫
      eqToHom (congrArg (fun k : V ⟶ A => L.obj ((map k).obj x)) u₂) ≫
      i.hom.app ((map b).obj x) ≫
      eqToHom (congrArg (fun k : V ⟶ A => L.obj ((map k).obj x)) u₃))
    (hu : e.vcomp (q.vcomp g) = e.vcomp (a.vcomp g))
    (h₁ : m.vcomp (q.vcomp g) = r.vcomp (q.vcomp g))
    (h₂ : r.vcomp (a.vcomp g) = b.vcomp (q.vcomp g))
    (h₃ : b.vcomp (a.vcomp g) = m.vcomp (a.vcomp g)) :
    ∃ j : Iso (C := F ⟶ G) (q.vcomp g) (a.vcomp g), StrongTrans.whiskerLeft e j.hom = eqToHom (C := U ⟶ G) hu ∧
      StrongTrans.whiskerLeft m j.hom =
        eqToHom (C := V ⟶ G) h₁ ≫ StrongTrans.whiskerLeft r j.hom ≫
        eqToHom (C := V ⟶ G) h₂ ≫ StrongTrans.whiskerLeft b j.hom ≫
        eqToHom (C := V ⟶ G) h₃ := by
  obtain ⟨j,hv,jo,jm⟩ := frameTransferAction (map q) (map a) (map g) L J π t ht i hi
  have hmap (p : F ⟶ A) : map (p.vcomp g) = map p ⋙ map g := by
    exact CoGrothendieck.map_comp_eq p g
  let k := eqToIso (hmap q) ≪≫ j ≪≫ (eqToIso (hmap a)).symm
  have hk (z : F.CoGrothendieck) : k.hom.app z = j.hom.app z := by
    dsimp only [k, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, NatTrans.comp_app]
    rw [eqToHom_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine frameTotalLift _ _ e m r b hu h₁ h₂ h₃ k ?_ ?_ ?_
  · intro z
    rw [hk]
    have h := hv z
    rw [hj] at h
    exact h.choose_spec
  · intro x
    rw [hk]
    exact jo ((map e).obj x) (congrArg (fun f : U ⟶ A => (map f).obj x) u₀) (unit x)
  · intro x
    rw [hk, hk, hk]
    exact jm ((map m).obj x) ((map r).obj x) ((map b).obj x) (congrArg (fun f : V ⟶ A => (map f).obj x) u₁)
      (congrArg (fun f : V ⟶ A => (map f).obj x) u₂)
      (congrArg (fun f : V ⟶ A => (map f).obj x) u₃) (mul x)

end HodgeAtoms
