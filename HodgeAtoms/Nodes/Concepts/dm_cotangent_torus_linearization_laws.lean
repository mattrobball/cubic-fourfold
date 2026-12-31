module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.action_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

/-- The relative cotangent complex lies in the quasi-coherent derived category. -/
private theorem cotangentObject_isDmSmallQcoh : IsDmSmallQcoh hX (A.cotangentObject hX hY) :=
  (isDmSmallQcoh_iff hX _).mpr fun i =>
    relativeDmCotangent_cohomology_isQuasicoherent A hX hY i

/-- On the entire action groupoid the computed isomorphism for the full relative
cotangent complex obeys the derived unit and multiplication equations. -/
@[blueprint "dm_cotangent_torus_linearization_laws"]
theorem dmCotangentTorusLinearizationLaws (hFlat : Flat G.hom)
    (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase)) :
    ∃ d : EquivariantActionGroupoidDescent S G hX actX (A.cotangentObject hX hY)
        hGX (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _),
      d.descentIso = dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat :=
  ⟨{ quasicoherent := cotangentObject_isDmSmallQcoh hX hY A
     descentIso := dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat
     faceDropAction := (equivariantLinearization_hbq S G actX).symm
     descentCocycle :=
       (dmCotangentTorusLinearization_cocycle m hX hY hGX hGY A B hFlat hTriple).trans
         (congrFun (actionGroupoidCocycleIso_eq S G hX (smallEtaleHasDerivedCategory _) actX
           (A.cotangentObject hX hY) hGX (smallEtaleHasDerivedCategory _) hTriple
           (smallEtaleHasDerivedCategory _) (equivariantLinearization_hbq S G actX).symm)
           (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat)).symm
     descentUnit :=
       (dmCotangentTorusLinearization_unit m hX hY hGX hGY A B hFlat).trans
         (actionGroupoidUnitIso_eq S G hX (smallEtaleHasDerivedCategory _) actX
           (A.cotangentObject hX hY) hGX (smallEtaleHasDerivedCategory _)).symm }, rfl⟩

end HodgeAtoms
