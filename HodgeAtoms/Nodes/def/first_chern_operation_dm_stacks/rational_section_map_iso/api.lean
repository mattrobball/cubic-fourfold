module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of the germ of a representative along an isomorphism of sheaves of modules is
the germ of the representative with the same dense open and the family postcomposed with the
isomorphism at every étale object. -/
theorem rationalSectionMapIso_mk
    {X : StackInGroupoids.{u}}
    {F G : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    (φ : F ≅ G) (r : rationalSectionRepresentative X F) :
    rationalSectionMapIso φ (rationalSection.mk r) =
      rationalSection.mk
        ⟨r.1,
          ⟨fun W => (φ.hom.val.app (op W.unop.1)).hom (r.2.1 (op W.unop)), by
            intro W W' g
            exact ((ConcreteCategory.congr_hom
              (φ.hom.val.naturality ((ObjectProperty.ι _).op.map g))
              (r.2.1 (op W.unop))).symm.trans
              (congrArg ((φ.hom.val.app (op W'.unop.1)).hom) (r.2.2 g)))⟩⟩ := by
  simp only [rationalSectionMapIso, rationalSection.lift_mk]

end HodgeAtoms.Stack
