module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

public section

open CategoryTheory Opposite
universe w v u
namespace HodgeAtoms.Stack.QuotientIso
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
variable {x y : QuotientObject J A B d}

/-- The isomorphism of sheaves underlying a quotient isomorphism. -/
abbrev carrierIso (f : QuotientIso x y) : x.torsor.sheaf ≅ y.torsor.sheaf where
  hom := f.toIso.hom.hom
  inv := f.toIso.inv.hom
  hom_inv_id := congrArg Sheaf.Torsor.Hom.hom f.toIso.hom_inv_id
  inv_hom_id := congrArg Sheaf.Torsor.Hom.hom f.toIso.inv_hom_id

/-- Quotient isomorphisms are determined by their underlying isomorphisms of sheaves. -/
theorem carrierIso_injective : Function.Injective (carrierIso (x := x) (y := y)) :=
  fun _ _ h => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext (congrArg Iso.hom h)))

/-- A group-equivariant isomorphism of the underlying sheaves over `B` defines a quotient
isomorphism. -/
abbrev ofCarrierIso (e : x.torsor.sheaf ≅ y.torsor.sheaf)
    (equivariant : ∀ (X : C) (a : A.obj.obj (op X)) (p : x.torsor.sheaf.obj.obj (op X)),
      e.hom.hom.app (op X) (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • e.hom.hom.app (op X) p)
    (compatible : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)),
      y.toB X (e.hom.hom.app (op X) p) = x.toB X p) : QuotientIso x y := by
  let f : x.torsor ⟶ y.torsor := ⟨e.hom, by
    rintro ⟨X⟩ g p
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op X)).surjective g
    simpa only [ofAdd_toAdd] using equivariant X a.toAdd p⟩
  refine ⟨⟨f, ⟨e.inv, ?_⟩, ?_, ?_⟩, compatible⟩
  · intro X g p
    have h (q : y.torsor.sheaf.obj.obj X) :
        e.hom.hom.app X (e.inv.hom.app X q) = q :=
      congrArg (fun k : y.torsor.sheaf ⟶ y.torsor.sheaf => k.hom.app X q) e.inv_hom_id
    apply Sheaf.Torsor.injective_app f X
    change e.hom.hom.app X (e.inv.hom.app X (g • p)) =
      f.hom.hom.app X (g • e.inv.hom.app X p)
    rw [h, f.map_smul]
    exact congrArg (g • ·) (h p).symm
  · exact Sheaf.Torsor.hom_ext e.hom_inv_id
  · exact Sheaf.Torsor.hom_ext e.inv_hom_id

end HodgeAtoms.Stack.QuotientIso

end
