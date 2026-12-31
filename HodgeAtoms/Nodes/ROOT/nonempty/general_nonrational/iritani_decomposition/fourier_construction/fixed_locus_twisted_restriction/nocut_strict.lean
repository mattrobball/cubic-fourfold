module
public import HodgeAtoms.Nodes.def.stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.curve_base_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_action_obj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.faithful_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forget_faithful
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.torus.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.factor_pull
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
attribute [local instance] degreeStableMapProperty_isClosed

namespace Stack
private theorem bigJFixed_product_snd_comp (T : Grp (Over S)) : ∀ {D A M : StackOver S} (q : StackOver.Hom D A) (b : StackOver.Hom A M),
      ((groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X b).left).vcomp
      (groupSchemeActionProjectionPseudofunctor T.X M) =
      (groupSchemeActionProjectionPseudofunctor T.X D).vcomp (q.left.vcomp b.left) := by
    intro D R C x y
    let r := (groupSchemeActionProductMap T.X x).left
    let s := (groupSchemeActionProductMap T.X y).left
    let v : StackInGroupoids.Hom (groupSchemeActionProduct T.X R).X R.X := groupSchemeActionProjectionPseudofunctor T.X R
    let t : StackInGroupoids.Hom (groupSchemeActionProduct T.X D).X D.X := groupSchemeActionProjectionPseudofunctor T.X D
    have h₁ := Category.assoc (obj := StackInGroupoids.{0}) r s (groupSchemeActionProjectionPseudofunctor T.X C)
    have h₂ := congrArg (Pseudofunctor.StrongTrans.vcomp r) (groupSchemeActionProductMap_projections T.X y).2
    have h₃ := Category.assoc (obj := StackInGroupoids.{0}) r v y.left
    have h₄ := congrArg (fun (f : StackInGroupoids.Hom (groupSchemeActionProduct T.X D).X R.X) => f.vcomp y.left) (groupSchemeActionProductMap_projections T.X x).2
    have h₅ := Category.assoc (obj := StackInGroupoids.{0}) t x.left y.left
    dsimp only [StackOver.toOver,stackInGroupoidsCategory] at h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₂.trans (h₃.symm.trans (h₄.trans h₅)))
seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The product of the parameter group with a family factoring through the fixed
target sees identical action and projection. -/
theorem bigJFixed_nocut_strict (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (F : Over S) (i : F ⟶ Y.over)
    (hi : ∀ {V : Over S} (g : V ⟶ T.X) (x : V ⟶ F), g • (x ≫ i) = x ≫ i)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let M := stableMapDMRealization Y n β
    let p := groupSchemeActionProjectionPseudofunctor T.X M
    let a := act.descendedAction.smul
    ∀ {U A : StackOver S} (q : StackOver.Hom U A) (b : StackOver.Hom A M),
    let τ := q.left.vcomp b.left
    (∀ z, let f := ((stableMapFamily Y n β).obj ((Pseudofunctor.CoGrothendieck.map τ).obj z)).fiber.of.obj
          ∃ x : f.curve.total ⟶ F.left, x ≫ i.left = f.map ≫ pullback.fst _ _) →
    let j := (groupSchemeActionProductMap T.X q).left.vcomp (groupSchemeActionProductMap T.X b).left
    j.vcomp a = j.vcomp p := by
  intro M p a U A q b τ hf j
  let w := groupSchemeActionProjectionPseudofunctor T.X U
  have e : j.vcomp p = w.vcomp τ := bigJFixed_product_snd_comp T q b
  have hp := bigJFixed_factor_pull (Y := Y) (n := n) (β := β) (W := U.X) (U := (groupSchemeActionProduct T.X U).X) i.left w τ (j.vcomp p)
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ e) hf
  have ha := bigJFixed_fixed_section Y T hT F i hi n β act (W := (groupSchemeActionProduct T.X U).X) (j.vcomp p) hp j rfl
  exact ha
end Stack
end HodgeAtoms
