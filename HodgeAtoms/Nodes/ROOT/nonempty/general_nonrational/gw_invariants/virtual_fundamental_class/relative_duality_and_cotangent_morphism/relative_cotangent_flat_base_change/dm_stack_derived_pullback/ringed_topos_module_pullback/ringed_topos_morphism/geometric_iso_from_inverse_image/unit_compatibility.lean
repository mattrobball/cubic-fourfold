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

/-- The unit compatibility equation for an inverse-image isomorphism and its
adjoint conjugate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.unit_compatibility"]
theorem geometricIsoFromInverseImage_unit_compatibility
    {f g : GeometricMorphism J K} (a : f.L ≅ g.L) :
    f.adj.unit ≫ Functor.whiskerRight a.hom f.R ≫
      Functor.whiskerLeft g.L (conjugateIsoEquiv f.adj g.adj a.symm).hom = g.adj.unit := by
  apply NatTrans.ext
  funext X
  change f.adj.unit.app X ≫ f.R.map (a.hom.app X) ≫
    (conjugateEquiv f.adj g.adj a.inv).app (g.L.obj X) = g.adj.unit.app X
  rw [(conjugateEquiv f.adj g.adj a.inv).naturality]
  rw [← Category.assoc, unit_conjugateEquiv]
  simp only [Category.assoc, ← g.R.map_comp, a.inv_hom_id_app,
    Functor.map_id]
  exact Category.comp_id _

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
