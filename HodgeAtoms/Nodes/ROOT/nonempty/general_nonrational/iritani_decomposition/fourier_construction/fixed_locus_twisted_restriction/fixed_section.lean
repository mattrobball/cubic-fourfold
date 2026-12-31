module
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.curve_base_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_action_obj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.faithful_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forget_faithful
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.torus.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
attribute [local instance] degreeStableMapProperty_isClosed

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The action and projection agree on a family of maps to the fixed target
as strong transformations, including the naturality cells. -/
theorem bigJFixed_fixed_section (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (F : Over S) (i : F ⟶ Y.over)
    (hi : ∀ {V : Over S} (g : V ⟶ T.X) (x : V ⟶ F), g • (x ≫ i) = x ≫ i)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    let M := stableMapDMRealization Y n β
    let p := groupSchemeActionProjectionPseudofunctor T.X M
    let a := act.descendedAction.smul
    ∀ {W : StackInGroupoids.{0}} (τ : StackInGroupoids.Hom W M.X),
    (∀ z, let f := ((stableMapFamily Y n β).obj ((Pseudofunctor.CoGrothendieck.map τ).obj z)).fiber.of.obj
          ∃ x : f.curve.total ⟶ F.left, x ≫ i.left = f.map ≫ pullback.fst _ _) →
    ∀ (j : StackInGroupoids.Hom W (groupSchemeActionProduct T.X M).X),
      j.vcomp p = τ → j.vcomp a = τ := by
  intro M p a W τ hf j hj
  subst τ
  have h := torusAction_comp_sliceExtensionMap_forgetful_eq_proj Y T hT n β
  rw [(torusStableMapPostcompositionAction Y T hT n β).smul_is_descent,
    ← act.smul_is_descent] at h
  let B := (StackOver.ofSlice (prestableCurveStack n S)
    (fun V => markedCurveStack_isGroupoid n (op V.unop.left)) (prestableCurveStack_isStack n S)).X
  let r : StackInGroupoids.Hom M.X B := stableMapExplicitAbsoluteForgetful Y n β
  refine bigJFixed_faithful_eq (B := B) (X := W) (Y := M.X) (j.vcomp a) (j.vcomp p)
    r (bigJFixed_forget_faithful Y n β) ?_ ?_
  · exact (Category.assoc (obj := StackInGroupoids.{0}) j a r).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp j) h).trans
        (Category.assoc (obj := StackInGroupoids.{0}) j p r).symm)
  · intro V z
    obtain ⟨x,hx⟩ := hf ⟨V.as.unop,z⟩
    unfold a
    rw [act.smul_is_descent]
    exact bigJFixed_fixed_action_obj Y T hT F i hi n β V ((j.app V).toFunctor.obj z) x hx
end HodgeAtoms
