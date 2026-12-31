module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalSmallPointed
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalSmallPointed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

open Pseudofunctor.CoGrothendieck (map)

set_option backward.isDefEq.respectTransparency false in
theorem normalSmallPointed_projected (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    NormalProjectedSections π b L E m h (normalSmallPointed π b L E m h hE ht) :=
  (normalSmallAction_projected π b L E m h hE ht).choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- The pointed action preserves all four witnesses on the very same total
equivalence, so any additional condition on that equivalence can be retained. -/
theorem normalSmallPointed_sectionData (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (R : (N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck) → Prop)
    (hr : R m) :
    NormalSectionData (normalSmallPointed π b L E m h hE ht) L E R := by
  obtain ⟨s,c,z,zero,v,hz,hc,hm,_⟩ := (normalSmallPointed_projected π b L E m h hE ht).witnesses
  exact ⟨⟨m,h,s,c,z,zero,v,hz,hc,hm,hr⟩⟩

end HodgeAtoms.Stack.CotangentLocal
