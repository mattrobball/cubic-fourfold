module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_locally
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.object_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Two families of genus-zero marked prestable curves over a scheme glue at one mark of each. -/
theorem oneNodeCurveGlued_exists {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) (X₁ : Family n₁ T) (X₂ : Family n₂ T) :
    ∃ X : Family k T,
      Nonempty (OneNodeCurveGlued i₁ i₂ e (familyOf X₁) (familyOf X₂) (familyOf X)) := by
  classical
  obtain ⟨𝒰, loc⟩ := exists_locally_glued i₁ i₂ e X₁ X₂
  let S := Sieve.ofArrows 𝒰.X 𝒰.f
  let b : S.arrows.category ⥤ Over T := ObjectProperty.ι _
  obtain ⟨Y₁, c₁, φ₁, b₁, p₁, u₁, v₁, w₁⟩ :=
    exists_pulled_arrows (fun U => markedCurveStack_isGroupoid n₁ U) b X₁
  obtain ⟨Y₂, c₂, φ₂, b₂, p₂, u₂, v₂, w₂⟩ :=
    exists_pulled_arrows (fun U => markedCurveStack_isGroupoid n₂ U) b X₂
  choose Y hY using fun h : S.arrows.category =>
    loc h.obj.hom h.property (Y₁ h) (Y₂ h) (c₁ h) (c₂ h) (b₁ h) (b₂ h)
  have g (h) := Classical.choice (hY h)
  obtain ⟨φ, p, u, v, hl, hr⟩ := exists_glued_curve_arrows (b ⋙ Over.forget T) Y₁ Y₂ Y g
    φ₁ φ₂ p₁ p₂ u₁ u₂ v₁ v₂
  obtain ⟨X, c, bc, w⟩ := exists_descended_object (fun U => markedCurveStack_isGroupoid k U)
    Scheme.fppfTopology (markedCurveStack_isStack k) S (cover_sieve_mem_fppf 𝒰) Y φ p u v
  exact ⟨X, OneNodeCurveGlued.exists_descent 𝒰 S rfl Y₁ c₁ φ₁ b₁ (fun f => ⟨p₁ f, w₁ f⟩)
    Y₂ c₂ φ₂ b₂ (fun f => ⟨p₂ f, w₂ f⟩) Y c φ bc (fun f => ⟨p f, w f⟩) g hl hr⟩

end HodgeAtoms
