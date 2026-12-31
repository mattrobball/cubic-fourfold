module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)



/-- Under the canonical two projection cells the nodal point of the glued stack family
is the first marking followed by the inclusion of its branch. -/
theorem bigJFixed_node_mark {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩) :
    let w := fib[N.s,⟨op T⟩].obj d
    let j := (N.sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d
    (m.point γ T (fib[N.l,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((N.overL.inv.as.app ⟨op T⟩).toNatTrans.app w))) ≫
        m.familyMap (fib[γ,⟨op T⟩].map j) =
      (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁ ≫
        (H.glue (CoGrothendieck.mk T d)).left.left := by
  intro w j
  rw [gl.left_point, ← gl.left_mark T d, Category.assoc, Category.assoc]
  apply congrArg (_ ≫ ·)
  apply InducedCategory.hom_ext
  have hc := H.left_comm ((CoGrothendieck.ι D.toSchPseudofunctor T).map j)
  rw [coGrothendieck_map_ι_map, coGrothendieck_map_ι_map,
    HodgeAtoms.markedCurveTotalMap_ι, HodgeAtoms.markedCurveTotalMap_ι] at hc
  exact hc
end HodgeAtoms.Stack
