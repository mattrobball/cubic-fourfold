module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne--Mumford stack, the two constructions of the comparison between the structure
sheaf of commutative rings and the ring-valued structure sheaf agree. Step of
`split_square_zero_etale_ideal`. -/
theorem splitEtale_structureSheafComparison_eq (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X) :
    (structureSheafComparison_gen X.toSchPseudofunctor).hom = (structureSheafComparison X).hom := by
  have hRing := structurePresheaf_isSheaf_gen X.toSchPseudofunctor
  have hComm : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hRing
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => RingCat.hom_ext (RingHom.ext fun x => ?_)))
  obtain ⟨V⟩ := W
  have main : ∀ y : (sheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).obj (op V),
      (structureSheafComparison_gen X.toSchPseudofunctor).hom.hom.app (op V) y =
        (structureSheafComparison X).hom.hom.app (op V) y := by
    intro x
    let s := (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).inv.app (op V) x
    have hx : (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op V) s = x :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.app (op V))
        (isoSheafify (etaleTopology X.toSchPseudofunctor) hComm).inv_hom_id) x
    have hgen : (structureSheafComparison_gen X.toSchPseudofunctor).hom.hom.app (op V) x =
        (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op V) s :=
      (congrArg ((structureSheafComparison_gen X.toSchPseudofunctor).hom.hom.app (op V)) hx.symm).trans
        (structureSheafComparison_gen_toSheafify X.toSchPseudofunctor V s)
    have hother : (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv.app (op V)
        ((structureSheafComparison X).hom.hom.app (op V) x) = s :=
      structureSheafComparison_hom_inv_app_apply hX hRing hComm V x
    have hback : (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op V)
          ((isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv.app (op V)
            ((structureSheafComparison X).hom.hom.app (op V) x)) =
        (structureSheafComparison X).hom.hom.app (op V) x :=
      ConcreteCategory.congr_hom (congrArg (fun f => f.app (op V))
        (isoSheafify (etaleTopology X.toSchPseudofunctor) hRing).inv_hom_id) _
    rw [hother] at hback
    exact hgen.trans hback
  exact main x

end HodgeAtoms.Stack
