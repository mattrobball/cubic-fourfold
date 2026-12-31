module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.retraction_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_kernel
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

/-- Push out along a retraction and extend the given map to the base stack. -/
theorem affineObstruction_retraction_glue {U Q V : Scheme.{u}}
    [IsAffine U] [IsAffine Q] [IsAffine V]
    (j : U ⟶ Q) (k : Q ⟶ V) (hk : IsSquareZeroThickening k)
    (r : Q ⟶ U) (hr : j ≫ r = 𝟙 U) {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (q : Rep U ⟶ S.toSchPseudofunctor) (t : Rep V ⟶ S.toSchPseudofunctor)
    (γ : schemeStackMap r ≫ q ≅ schemeStackMap k ≫ t) :
    ∃ (W : Scheme.{u}) (_ : IsAffine W) (b : V ⟶ W) (l : U ⟶ W),
      IsPushout k r b l ∧ IsSquareZeroThickening l ∧ (j ≫ k) ≫ b = l ∧
        (∀ x : Γ(V, ⊤), k.appTop x = 0 ↔
          ∃! y : RingHom.ker l.appTop.hom, b.appTop y.val = x) ∧
        (∀ y : RingHom.ker l.appTop.hom, k.appTop (b.appTop y.val) = 0) ∧
        (∃ v : Rep W ⟶ S.toSchPseudofunctor, Nonempty (schemeStackMap b ≫ v ≅ t)) := by
  obtain ⟨W, hW, b, l, h, hl, he, hp⟩ :=
    affineObstruction_retraction_pushout j k hk r hr
  have hw := (schemeStackMap_comp_eq r l).symm.trans
    ((congrArg schemeStackMap h.w.symm).trans (schemeStackMap_comp_eq k b))
  obtain ⟨v, _, d, _⟩ := exists_stack_thickening_pushout_coherent_gluing
    k r hk b l h hw S hS q t γ
  exact ⟨W, hW, b, l, h, hl, he, hp, fun y => appTop_ker_map h.w.symm y, v, ⟨d⟩⟩

end HodgeAtoms.Stack
