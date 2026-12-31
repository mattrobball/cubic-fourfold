module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data

public section

open CategoryTheory CategoryTheory.Limits
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The counit compatibility equation for an inverse-image isomorphism and its
adjoint conjugate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.counit_compatibility"]
theorem geometricIsoFromInverseImage_counit_compatibility
    {f g : GeometricMorphism J K} (a : f.L ≅ g.L) :
    Functor.whiskerRight (conjugateIsoEquiv f.adj g.adj a.symm).hom f.L ≫
      Functor.whiskerLeft g.R a.hom ≫ g.adj.counit = f.adj.counit := by
  apply NatTrans.ext
  funext X
  change f.L.map ((conjugateEquiv f.adj g.adj a.inv).app X) ≫
    a.hom.app (g.R.obj X) ≫ g.adj.counit.app X = f.adj.counit.app X
  rw [← Category.assoc, a.hom.naturality, Category.assoc,
    conjugateEquiv_counit]
  simp only [← Category.assoc, a.hom_inv_id_app, Category.id_comp]

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
