module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

section

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
  {hX : IsDeligneMumford X} {act : DmStackGroupAction (G := G) X toBase}
  [i₀ : HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
  {hT : IsDeligneMumford (tripDom (G := G) toBase)}
  {i₁ : HasDerivedCategory.{u + 1}
    (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
  {i₂ : HasDerivedCategory.{u + 1} (DifferentialStackModules (tripDom (G := G) toBase))}
  {K : DerivedCategory (DifferentialStackModules X)}

/-- The cocycle equation of an action descent, written for its three faces. -/
theorem EquivariantActionGroupoidDescent.cocycle_faces
    (D : EquivariantActionGroupoidDescent S G hX act K hP i₁ hT i₂) :
    (dmStackDerivedPullback act.mulWhisker hP hT).mapIso D.descentIso =
      dmDerivedCocycleIso hX hP hT i₀ i₁ i₂
        (act.mulWhisker_snd.trans act.faceDrop_snd.symm) D.faceDropAction
        act.mul_smul.symm K D.descentIso := by
  have h := D.descentCocycle
  dsimp only at h
  rw [actionGroupoidCocycleIso_eq] at h
  exact h

/-- The unit equation of an action descent, written for its section. -/
theorem EquivariantActionGroupoidDescent.unit_face
    (D : EquivariantActionGroupoidDescent S G hX act K hP i₁ hT i₂) :
    (dmStackDerivedPullback act.unitMap hP hX).mapIso D.descentIso =
      dmDerivedUnitIso hX hP i₀ i₁ act.unitMap_snd act.one_smul K := by
  have h := D.descentUnit
  dsimp only at h
  rw [actionGroupoidUnitIso_eq] at h
  exact h

end

end HodgeAtoms
