module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_meeting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

/-- The family `N` of curves over `D`, glued from two families at one node, is the family given by the
gluing `H` of the marked curves of the objects of `D`: on points the two pieces of `N` are the gluing maps
of `H`, and the two sections of `N` are the marks `i₁` and `i₂`. -/
structure OneNodeFamily.IsGluingOf {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
      (Pseudofunctor.StrongTrans.vcomp γ m.b)) : Prop where
  left_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₁ q₁).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[N.l,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((N.overL.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₁.point a₁ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₁ q₁),⟨op T⟩].obj w))).left.left
  right_point : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack a₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
    m.point γ T (fib[N.r,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((N.overR.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
      m₂.point a₂ T w ≫ (H.glue (CoGrothendieck.mk T (fib[(pulledCurves a₂ q₂),⟨op T⟩].obj w))).right.left
  left_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₁.point a₁ T (fib[N.s,⟨op T⟩].obj d) ≫
        m₁.familyMap (fib[a₁,⟨op T⟩].map ((N.sectionL.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₁.family (fib[a₁,⟨op T⟩].obj d)).marking i₁
  right_mark : ∀ (T : Scheme.{0}) (d : D.toSchPseudofunctor.obj ⟨op T⟩),
    m₂.point a₂ T (fib[N.t,⟨op T⟩].obj d) ≫
        m₂.familyMap (fib[a₂,⟨op T⟩].map ((N.sectionR.inv.as.app ⟨op T⟩).toNatTrans.app d)) =
      (m₂.family (fib[a₂,⟨op T⟩].obj d)).marking i₂

/-- **The family of curves of a gluing.** Marked curves over the objects of an algebraic stack `D`, glued
at one mark of each, give a family over `D` glued from the two universal curves pulled back to `D` along
one section of each. -/
theorem exists_nodeFamily {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (_ : IsAlgebraicStack D)
    (_ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
      (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)) (a₁.vcomp s₁) (γ.vcomp s)))
    (_ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
      (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)) (a₂.vcomp s₂) (γ.vcomp s)))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b)) :
    ∃ N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂), N.IsGluingOf H := by
  obtain ⟨hL,nL⟩ := nodeFamilyPoint m₁ a₁
  obtain ⟨l,ol,pL⟩ := nodeFamilySection m γ π(a₁,q₁)
    (fun z => m₁.point a₁ z.base z.fiber ≫ (H.glue ((CoGrothendieck.map π(a₁,q₁)).obj z)).left.left)
    (fun z => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w _)).trans (hL _ _)))
    (fun {z w} f => by
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (H.left_comm
        ((CoGrothendieck.map π(a₁,q₁)).map f))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (H.glue ((CoGrothendieck.map π(a₁,q₁)).obj w)).left.left.hom)
            (nL f)).trans (Category.assoc _ _ _)))))
  obtain ⟨σ,sl,mL⟩ := nodeFamilySection m₁ a₁ (K := D) (Pseudofunctor.StrongTrans.id _)
    (fun z => (m₁.family (fib[a₁,⟨op z.base⟩].obj z.fiber)).marking i₁)
    (fun z => MarkedCurveFamily.marking_comp_hom _ _) (fun {z w} f => by
      have h := markedCurveTotalMap_marking ((CoGrothendieck.map (a₁.vcomp m₁.b)).map
        ((CoGrothendieck.map (Pseudofunctor.StrongTrans.id D.toSchPseudofunctor)).map f)) i₁
      rw [Stack.markedCurveTotalMap_def] at h
      exact h)
  obtain ⟨hR,nR⟩ := nodeFamilyPoint m₂ a₂
  obtain ⟨r,or₀,pR⟩ := nodeFamilySection m γ π(a₂,q₂)
    (fun z => m₂.point a₂ z.base z.fiber ≫ (H.glue ((CoGrothendieck.map π(a₂,q₂)).obj z)).right.left)
    (fun z => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w _)).trans (hR _ _)))
    (fun {z w} f => by
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (H.right_comm
        ((CoGrothendieck.map π(a₂,q₂)).map f))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (H.glue ((CoGrothendieck.map π(a₂,q₂)).obj w)).right.left.hom)
            (nR f)).trans (Category.assoc _ _ _)))))
  obtain ⟨τ,sr,mR⟩ := nodeFamilySection m₂ a₂ (K := D) (Pseudofunctor.StrongTrans.id _)
    (fun z => (m₂.family (fib[a₂,⟨op z.base⟩].obj z.fiber)).marking i₂)
    (fun z => MarkedCurveFamily.marking_comp_hom _ _) (fun {z w} f => by
      have h := markedCurveTotalMap_marking ((CoGrothendieck.map (a₂.vcomp m₂.b)).map
        ((CoGrothendieck.map (Pseudofunctor.StrongTrans.id D.toSchPseudofunctor)).map f)) i₂
      rw [Stack.markedCurveTotalMap_def] at h
      exact h)
  obtain ⟨i,hi⟩ := nodeFamilyMeeting (m := m) (m₁ := m₁) (m₂ := m₂) H l r σ τ ol or₀ sl sr pL pR mL mR
  have atlas := nodeFamilyCharts (m := m) (m₁ := m₁) (m₂ := m₂) H l r σ τ ol or₀ sl sr pL pR mL mR
  exact ⟨⟨l,r,σ,τ,ol,or₀,sl,sr,i,hi,atlas⟩,⟨pL,pR,mL,mR⟩⟩

end HodgeAtoms.Stack
