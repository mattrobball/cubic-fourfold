module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

/-- The comparison between the two structure sheaves respects their sheafification units. -/
theorem structureSheafComparison_gen_toSheafify (X : SchPseudofunctor.{u})
    (V : AlgebraicSpaceEtaleObject X) (s : (structurePresheaf X).obj (op V)) :
    (structureSheafComparison_gen X).hom.hom.app (op V)
      ((toSheafify (etaleTopology X) (structurePresheaf X)).app (op V) s) =
    (toSheafify (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)).app (op V) s := by
  let hc : Presheaf.IsSheaf (etaleTopology X) (structurePresheaf X) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) (structurePresheaf_isSheaf_gen X)
  have hnat : (structureSheafComparison_gen X).hom.hom =
      ((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (isoSheafify (etaleTopology X) hc).inv ≫
      (isoSheafify (etaleTopology X) (structurePresheaf_isSheaf_gen X)).hom := by
    rfl
  rw [hnat]
  simp only [NatTrans.comp_app, isoSheafify_inv, isoSheafify_hom,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app]
  have h := congrFun (congrArg (fun f => f.app (op V))
    (toSheafify_sheafifyLift (etaleTopology X) (𝟙 (structurePresheaf X)) hc)) s
  change (toSheafify (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)).app (op V)
      ((sheafifyLift (etaleTopology X) (𝟙 (structurePresheaf X)) hc).app (op V)
        ((toSheafify (etaleTopology X) (structurePresheaf X)).app (op V) s)) = _
  exact congrArg ((toSheafify (etaleTopology X)
    (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)).app (op V)) h

/-- The comparison of a stack in groupoids equals the comparison of its
underlying scheme pseudofunctor: both are built from the same two
sheafification units of the commutative-ring and ring-valued structure
sheaves, and differ only in the proofs that the structure presheaf is a
sheaf. -/
theorem structureSheafComparison_eq_gen (X : StackInGroupoids.{u}) :
    structureSheafComparison X = structureSheafComparison_gen X.toSchPseudofunctor := by
  rfl

end HodgeAtoms.Stack
