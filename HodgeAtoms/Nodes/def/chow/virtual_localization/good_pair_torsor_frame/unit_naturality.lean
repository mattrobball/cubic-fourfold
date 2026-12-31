module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.automorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.retract_descent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

/-- After restricting to the unit, every morphism commutes with the descent isomorphisms. -/
theorem EquivariantActionGroupoidDescent.unit_naturality {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (action : DmStackGroupAction (S := S) (G := G) X toBase)
    {K L : DerivedCategory (DifferentialStackModules X)}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hP (smallEtaleHasDerivedCategory _) hT
      (smallEtaleHasDerivedCategory _))
    (descL : EquivariantActionGroupoidDescent S G hX action L hP (smallEtaleHasDerivedCategory _) hT
      (smallEtaleHasDerivedCategory _))
    (f : K ⟶ L) :
    let P := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP
      (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
    let A := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      action.smul hX hP (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
    let e := desc.descentIso
    let e' := descL.descentIso
    (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X action.unitMap hP hX
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory X)).map
      (P.map f ≫ e'.hom) =
    (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X action.unitMap hP hX
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory X)).map
      (e.hom ≫ A.map f) := by
  dsimp only
  have h₁u := congrArg Iso.hom (EquivariantActionGroupoidDescent.mapIso_unit hX action desc)
  have h₂u := congrArg Iso.hom (EquivariantActionGroupoidDescent.mapIso_unit hX action descL)
  simp only [Functor.mapIso_hom] at h₁u h₂u
  rw [Functor.map_comp, Functor.map_comp, h₁u, h₂u]
  exact dmDerivedUnitIso_naturality hX (hProd := hP) action f

end HodgeAtoms
