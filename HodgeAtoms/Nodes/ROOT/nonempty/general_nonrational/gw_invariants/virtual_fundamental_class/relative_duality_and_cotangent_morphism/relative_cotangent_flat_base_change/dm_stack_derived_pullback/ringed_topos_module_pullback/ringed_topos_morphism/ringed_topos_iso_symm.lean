module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Invert an invertible 2-morphism of ringed-topos morphisms. -/
def ringedToposIsoSymm {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g : Sheaf.RingedToposMorphism R S}
    (e : Sheaf.RingedToposMorphism.Iso f g) : Sheaf.RingedToposMorphism.Iso g f := by
  let t := Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
    (f := g.geometric) (g := f.geometric) e.toGeometricIso.alpha.symm
  refine Sheaf.RingedToposMorphism.Iso.mk t ?_
  have hcomp := Sheaf.RingedToposMorphism.twoMorphismComparisonFunctoriality.2
    f.geometric g.geometric f.geometric e.toGeometricIso t
  have hId : e.toGeometricIso.alpha ≪≫ t.alpha = Iso.refl f.geometric.L := by
    change e.toGeometricIso.alpha ≪≫ e.toGeometricIso.alpha.symm = Iso.refl f.geometric.L
    exact Iso.self_symm_id e.toGeometricIso.alpha
  have hfun : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).hom.app R ≫
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R = 𝟙 _ := by
    have h1 := congrArg (fun i => i.hom.app R) hcomp
    have h2 : Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
        (f := f.geometric) (g := f.geometric) (e.toGeometricIso.alpha ≪≫ t.alpha) =
        Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
          (f := f.geometric) (g := f.geometric) (Iso.refl f.geometric.L) := by
      congr 1
    rw [h2, Sheaf.RingedToposMorphism.twoMorphismComparisonFunctoriality.1] at h1
    exact h1.symm
  apply (cancel_epi ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).hom.app R)).mp
  rw [← Category.assoc, hfun, Category.id_comp, e.structureMap_compat]

end HodgeAtoms.Stack
