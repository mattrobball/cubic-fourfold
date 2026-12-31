module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition

public section

namespace CategoryTheory.Sheaf.RingedToposMorphism.Iso

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g h : RingedToposMorphism R S}

/-- The underlying geometric isomorphism determines the ringed-topos 2-isomorphism. -/
@[ext]
theorem ext {a b : Iso f g} (e : a.toGeometricIso = b.toGeometricIso) : a = b := by
  cases a
  cases b
  cases e
  rfl

/-- The underlying geometric isomorphism of a constructed 2-isomorphism. -/
@[simp]
theorem mk_toGeometricIso (a : GeometricMorphism.Iso f.geometric g.geometric)
    (ha : (inverseImageTwoMorphismComparison a).hom.app R ≫ g.structureMap =
      f.structureMap) : (Iso.mk a ha).toGeometricIso = a :=
  rfl

/-- The inverse-image part of a vertical composite is the composite of its inverse-image parts. -/
@[simp]
theorem trans_alpha (a : Iso f g) (b : Iso g h) :
    (Iso.trans a b).toGeometricIso.alpha = a.toGeometricIso.alpha ≪≫ b.toGeometricIso.alpha :=
  rfl

end CategoryTheory.Sheaf.RingedToposMorphism.Iso
