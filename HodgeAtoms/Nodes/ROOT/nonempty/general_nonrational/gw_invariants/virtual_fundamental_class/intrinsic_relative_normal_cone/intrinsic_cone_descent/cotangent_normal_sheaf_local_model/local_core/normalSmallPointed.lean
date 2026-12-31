module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.normal_small_action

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

include h in
set_option backward.isDefEq.respectTransparency false in
/-- Choose a pointed action together with the section witnesses on the given total model. -/
theorem exists_normalSmallPointed_sectionData (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    ∃ act : PointedContractingA1Action X N π b,
    ∀ (R : (N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck) → Prop),
    R m → NormalSectionData act L E R := by
  refine (normalSmallAction π b L E m h hE ht).elim fun act hw => ?_
  refine ⟨act, fun R hr => ⟨⟨m, h, ?_⟩⟩⟩
  refine hw.elim fun s hs => ?_
  refine hs.elim fun c hc => ?_
  refine hc.elim fun z hz => ?_
  refine hz.elim fun zero hzero => ?_
  exact ⟨s, c, z, zero, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2, hr⟩

/-- Choose the coherent action before specializing to the derived module arrow. -/
def normalSmallPointed (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    PointedContractingA1Action X N π b :=
  (normalSmallAction_projected π b L E m h hE ht).choose

end HodgeAtoms.Stack.CotangentLocal
