module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.coordinateIsogeny
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion

/-!
# Equivariant maps from a stack with trivial action to torus obstruction data

Names for the maps of stacks underlying equivariant maps from a stack with trivial action to the
ambient stack and to the fixed stack, and for descents of the restricted obstruction complex.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.TorusObstructionFixedData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

variable {k : Type} [Field k] (D : TorusObstructionFixedData k)
  (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))

/-- The map of stacks underlying an equivariant map to the ambient stack. -/
abbrev mapToAmbient (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action) :
    StackOver.Hom (OnBase F) D.space.toStackOver :=
  coherentActionUnderlyingMap Tor(k, 1) F (trivialEquivariantDMStack F hF 1).action D.space.stack
    D.ambient.action a

/-- The map of stacks underlying an equivariant map to the fixed stack. -/
abbrev mapToFixed (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action) :
    StackOver.Hom (OnBase F) D.fixed.toStackOver :=
  coherentActionUnderlyingMap Tor(k, 1) F (trivialEquivariantDMStack F hF 1).action D.inclusion.stack
    D.fixed.action t

variable (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)

/-- The restriction of the obstruction complex along an equivariant map to the ambient stack. -/
abbrev complexOn : DerivedCategory (DifferentialStackModules (OnBase F).X) :=
  (dmStackDerivedPullback (D.mapToAmbient F hF a).left D.space.isDM.1 hF.1).obj D.theory.E

/-- Descents of the restricted obstruction complex for the trivial action. -/
abbrev DescentOn := EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X hF.1
  (trivialDmStackGroupAction Spl(k, 1) F) (D.complexOn F hF a)
  (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
  (smallEtaleHasDerivedCategory _)
  (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
  (smallEtaleHasDerivedCategory _)

/-- A descent of the restricted obstruction complex is the restriction of the given descent. -/
abbrev IsRestrictedDescentOn (desc : D.DescentOn F hF a) : Prop :=
  IsRestrictedActionGroupoidIso (F := (OnBase F).X) (X := D.space.toStackOver.X)
    (D.mapToAmbient F hF a).left D.coordinateIsogeny
    (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
    (actFst (G := (Spl(k, 1)).X) (OnBase F).toBase)
    (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver) D.action.smul
    (groupSchemeActionProjectionPseudofunctor (Spl(k, 1)).X (OnBase F))
    (trivialDmStackGroupAction Spl(k, 1) F).smul D.space.isDM.1 hF.1
    (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase F) hF.1)
    D.theory.E D.theory.descent.descentIso desc.descentIso

end HodgeAtoms.TorusObstructionFixedData
