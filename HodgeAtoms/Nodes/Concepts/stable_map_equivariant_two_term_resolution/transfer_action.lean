module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.EqToHom

public noncomputable section
open CategoryTheory
namespace HodgeAtoms
variable {A B C D Z : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Category* Z]

set_option backward.isDefEq.respectTransparency false in
/-- An invariant structure on a functor transfers through a fully faithful comparison over a base. The transferred components are vertical and satisfy all unit and multiplication diagrams satisfied by the original components. -/
theorem frameTransferAction (p a : Z ⥤ A) (K : A ⥤ B) (L : A ⥤ C)
    (J : B ⥤ C) [J.Full] [J.Faithful] (π : C ⥤ D)
    (e : K ⋙ J ≅ L) (he : ∀ x, ∃ h, π.map (e.hom.app x) = eqToHom h)
    (i : p ⋙ L ≅ a ⋙ L) (hi : ∀ z, ∃ h, π.map (i.hom.app z) = eqToHom h) :
    ∃ j : p ⋙ K ≅ a ⋙ K,
      (∀ z, ∃ h, (J ⋙ π).map (j.hom.app z) = eqToHom h) ∧
      (∀ z (h : p.obj z = a.obj z), i.hom.app z = eqToHom (congrArg L.obj h) →
        j.hom.app z = eqToHom (congrArg K.obj h)) ∧
      ∀ x y z (h₁ : p.obj x = p.obj y) (h₂ : a.obj y = p.obj z) (h₃ : a.obj z = a.obj x),
        i.hom.app x = eqToHom (congrArg L.obj h₁) ≫ i.hom.app y ≫
          eqToHom (congrArg L.obj h₂) ≫ i.hom.app z ≫ eqToHom (congrArg L.obj h₃) →
        j.hom.app x = eqToHom (congrArg K.obj h₁) ≫ j.hom.app y ≫
          eqToHom (congrArg K.obj h₂) ≫ j.hom.app z ≫ eqToHom (congrArg K.obj h₃) := by
  let u : (p ⋙ K) ⋙ J ≅ (a ⋙ K) ⋙ J :=
    Functor.isoWhiskerLeft p e ≪≫ i ≪≫ Functor.isoWhiskerLeft a e.symm
  let v (z : Z) : (p ⋙ K).obj z ≅ (a ⋙ K).obj z := J.preimageIso (u.app z)
  have hv (z : Z) : J.map (v z).hom = u.hom.app z := J.map_preimage _
  let j : p ⋙ K ≅ a ⋙ K := NatIso.ofComponents v (fun {x y} f => by
    apply J.map_injective
    rw [J.map_comp, J.map_comp, hv, hv]
    exact u.hom.naturality f)
  have hj (z : Z) : J.map (j.hom.app z) =
      e.hom.app (p.obj z) ≫ i.hom.app z ≫ e.inv.app (a.obj z) := hv z
  have et {x y : A} (h : x = y) :
      J.map (eqToHom (congrArg K.obj h)) ≫ e.hom.app y =
        e.hom.app x ≫ eqToHom (congrArg L.obj h) := by
    subst y
    simp
  have jt (z : Z) : J.map (j.hom.app z) ≫ e.hom.app (a.obj z) =
      e.hom.app (p.obj z) ≫ i.hom.app z := by
    erw [hj, Category.assoc, Category.assoc, e.inv_hom_id_app, Category.comp_id]
  refine ⟨j, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨h₁, h₁'⟩ := he (p.obj z)
    obtain ⟨h₂, h₂'⟩ := hi z
    obtain ⟨h₃, h₃'⟩ := he (a.obj z)
    have he' : π.map (e.inv.app (a.obj z)) = eqToHom h₃.symm := by
      apply (cancel_epi (π.map (e.hom.app (a.obj z)))).mp
      rw [← π.map_comp, e.hom_inv_id_app, π.map_id, h₃', eqToHom_trans, eqToHom_refl]
    refine ⟨(h₁.trans h₂).trans h₃.symm, ?_⟩
    change π.map (J.map (j.hom.app z)) = _
    rw [hj, π.map_comp, π.map_comp, h₁', h₂', he', eqToHom_trans, eqToHom_trans]
  · intro z h h0
    apply J.map_injective
    apply (cancel_mono (e.hom.app (a.obj z))).mp
    rw [jt, et h, h0]
  · intro x y z h₁ h₂ h₃ hm
    apply J.map_injective
    apply (cancel_mono (e.hom.app (a.obj x))).mp
    rw [jt, hm]
    simp only [J.map_comp, Category.assoc]
    rw [et h₃, ← Category.assoc (J.map (j.hom.app z)), jt z, Category.assoc,
      ← Category.assoc (J.map (eqToHom (congrArg K.obj h₂))), et h₂, Category.assoc,
      ← Category.assoc (J.map (j.hom.app y)), jt y, Category.assoc,
      ← Category.assoc (J.map (eqToHom (congrArg K.obj h₁))), et h₁, Category.assoc]

end HodgeAtoms
