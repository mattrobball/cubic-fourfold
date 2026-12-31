module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of rational sections along an isomorphism of sheaves of modules: a
representative is postcomposed with the isomorphism at every etale object. -/
@[blueprint "rational_section_map_iso"]
noncomputable def rationalSectionMapIso
    {X : StackInGroupoids.{u}}
    {F G : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    (φ : F ≅ G) :
    rationalSection X F → rationalSection X G :=
  rationalSection.lift
    (fun r => rationalSection.mk
      ⟨r.1,
        ⟨fun W => (φ.hom.val.app (op W.unop.1)).hom (r.2.1 (op W.unop)), by
          intro W W' g
          exact ((ConcreteCategory.congr_hom
            (φ.hom.val.naturality ((ObjectProperty.ι _).op.map g))
            (r.2.1 (op W.unop))).symm.trans
            (congrArg ((φ.hom.val.app (op W'.unop.1)).hom) (r.2.2 g)))⟩⟩)
    (fun a b h => by
      obtain ⟨B, hBA, hagree⟩ := h
      exact rationalSection.sound ⟨B, hBA, fun V => congrArg _ (hagree V)⟩)

end HodgeAtoms.Stack
