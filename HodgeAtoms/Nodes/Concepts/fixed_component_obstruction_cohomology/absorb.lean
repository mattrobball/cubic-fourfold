module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.cotangent_invariant
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "Base" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))

local infixr:80 " ⋆ᵥ " => Pseudofunctor.StrongTrans.vcomp

/-- The full composite factors through the trivial character projector. -/
theorem fixedFullComposite_projector_absorb (R : D.RestrictedLinearization)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.fixedStack.X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (D.fixedInclusion.left ⋆ᵥ D.space.toStackOver.toBase) (D.fixedStack.toBase ⋆ᵥ (Base).toBase)) :
    let hS := schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
    let δ := (RelativeDmCotangentDescent D.space.isDM.1 D.fixedStack_isDM.1
      hS.isAlgebraicStack hS.isAlgebraicStack D.space.toStackOver.toBase D.fixedStack.toBase
      D.fixedInclusion.left (Base).toBase cell D.theory.underlying.presentation D.cotangent).val
    let c := (dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map
      D.theory.underlying.morphism ≫ δ
    derivedWeightProjector r D.inclusion.stack D.fixedStack_isDM.1 D.restrictedComplex
      R.descent 1 ≫ c = c := by
  intro hS δ c
  have hM := (isDmSmallQcoh_iff D.fixedStack_isDM.1
    (D.cotangent.cotangentObject D.fixedStack_isDM.1 hS.isAlgebraicStack)).mpr
    (relativeDmCotangent_cohomology_isQuasicoherent D.cotangent D.fixedStack_isDM.1 hS.isAlgebraicStack)
  exact derivedWeightProjector_one_absorb r D.inclusion.stack D.fixedStack_isDM.1
    R.descent hM c (D.fixedFullComposite_descent_invariant R cell)

end HodgeAtoms.EquivariantFixedComponentData
