module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public section

open CategoryTheory

universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism.Iso

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {f g : RingedToposMorphism R S}

/-- An invertible 2-morphism of ringed-topos morphisms is determined by its
inverse-image part: the direct-image part is the adjoint conjugate of the
inverse inverse-image part. -/
theorem eq_of_alpha_eq (α β : Iso f g)
    (hα : α.toGeometricIso.alpha = β.toGeometricIso.alpha) : α = β := by
  have hgeo : ∀ t : GeometricMorphism.Iso f.geometric g.geometric,
      t = RingedToposMorphism.geometricIsoFromInverseImage t.alpha := by
    intro t
    cases t with
    | mk a b hu hc =>
      have hb : b = conjugateIsoEquiv f.geometric.adj g.geometric.adj a.symm :=
        Sheaf.geometricIso_beta_eq_conjugate (GeometricMorphism.Iso.mk a b hu hc)
      subst hb
      rfl
  apply Iso.ext
  rw [hgeo α.toGeometricIso, hgeo β.toGeometricIso, hα]

end CategoryTheory.Sheaf.RingedToposMorphism.Iso
