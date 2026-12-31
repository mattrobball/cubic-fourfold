module

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
universe u

/-- The transpose of the induced étale structure map is the structure sheaf ring map. -/
theorem inducedEtale_structureMap_homEquiv
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let R := inducedEtaleRingedToposMorphism g hX hX'
    let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction R.geometric
    (adj.homEquiv (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)) R.structureMap =
        structureSheafRingMap g hX hX' := by
  exact (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
    (inducedEtaleRingedToposMorphism g hX hX').geometric).homEquiv_unit _ _ _ |>.trans
      (EtaleDiffLF.inducedEtale_unit_comp_structureMap_public g hX hX')

/-- Precomposing the induced structure map transposes to precomposition by the ring map. -/
theorem inducedEtale_mapped_transpose_precomp
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (T : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1})
    (b : T ⟶ structureSheafCommRing X.toSchPseudofunctor) :
    let R := inducedEtaleRingedToposMorphism g hX hX'
    let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction R.geometric
    let Q := sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u + 1})
    Q.map ((adj.homEquiv T (structureSheafCommRing X'.toSchPseudofunctor))
      ((Sheaf.ringedInverseImage R.geometric).map b ≫ R.structureMap)) =
      Q.map b ≫ Q.map (structureSheafRingMap g hX hX') := by
  let R := inducedEtaleRingedToposMorphism g hX hX'
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction R.geometric
  let Q := sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u + 1})
  have hn := adj.homEquiv_naturality_left b R.structureMap
  have hs := inducedEtale_structureMap_homEquiv g hX hX'
  exact (congrArg Q.map (hn.trans (congrArg (b ≫ ·) hs))).trans (Q.map_comp b _)

end HodgeAtoms.Stack
