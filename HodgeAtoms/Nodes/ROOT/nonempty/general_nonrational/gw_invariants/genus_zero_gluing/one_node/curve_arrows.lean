module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Two commuting squares side by side form a commuting rectangle. -/
theorem curveArrows_comp_square {A : Type*} [Category* A] {a₁ a₂ a₃ c₁ c₂ c₃ : A} {l₁ : a₁ ⟶ c₁}
    {l₂ : a₂ ⟶ c₂} {l₃ : a₃ ⟶ c₃} {p : a₁ ⟶ a₂} {p' : a₂ ⟶ a₃} {m : c₁ ⟶ c₂} {m' : c₂ ⟶ c₃}
    {P : a₁ ⟶ a₃} {M : c₁ ⟶ c₃} (hP : P = p ≫ p') (hM : M = m ≫ m') (h : l₁ ≫ m = p ≫ l₂)
    (h' : l₂ ≫ m' = p' ≫ l₃) : l₁ ≫ M = P ≫ l₃ := by
  rw [hP, hM, ← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- The arrows between glued families of curves that come from the arrows of the pieces. -/
theorem exists_glued_curve_arrows {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {D : Type*} [Category* D] (b : D ⥤ Scheme.{u})
    (X₁ : ∀ z, Family n₁ (b.obj z)) (X₂ : ∀ z, Family n₂ (b.obj z)) (X : ∀ z, Family k (b.obj z))
    (g : ∀ z, OneNodeCurveGlued i₁ i₂ e (familyOf (X₁ z)) (familyOf (X₂ z)) (familyOf (X z)))
    (φ₁ : ∀ {z w : D}, (z ⟶ w) → ((CoGrothendieck.mk (b.obj z) (X₁ z) :
      CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk (b.obj w) (X₁ w)))
    (φ₂ : ∀ {z w : D}, (z ⟶ w) → ((CoGrothendieck.mk (b.obj z) (X₂ z) :
      CoGrothendieck (markedCurveStack.{u} n₂)) ⟶ CoGrothendieck.mk (b.obj w) (X₂ w)))
    (b₁ : ∀ {z w : D} (f : z ⟶ w), (φ₁ f).base = b.map f)
    (b₂ : ∀ {z w : D} (f : z ⟶ w), (φ₂ f).base = b.map f)
    (u₁ : ∀ z, φ₁ (𝟙 z) = 𝟙 _) (u₂ : ∀ z, φ₂ (𝟙 z) = 𝟙 _)
    (c₁ : ∀ {z w t : D} (f : z ⟶ w) (f' : w ⟶ t), φ₁ (f ≫ f') = φ₁ f ≫ φ₁ f')
    (c₂ : ∀ {z w t : D} (f : z ⟶ w) (f' : w ⟶ t), φ₂ (f ≫ f') = φ₂ f ≫ φ₂ f') :
    ∃ (φ : ∀ {z w : D}, (z ⟶ w) → ((CoGrothendieck.mk (b.obj z) (X z) :
        CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk (b.obj w) (X w))),
      (∀ {z w : D} (f : z ⟶ w), (φ f).base = b.map f) ∧
      (∀ z, φ (𝟙 z) = 𝟙 _) ∧
      (∀ {z w t : D} (f : z ⟶ w) (f' : w ⟶ t), φ (f ≫ f') = φ f ≫ φ f') ∧
      (∀ {z w : D} (f : z ⟶ w), (g z).left.left.hom ≫ markedCurveTotalMap (φ f) =
        markedCurveTotalMap (φ₁ f) ≫ (g w).left.left.hom) ∧
      ∀ {z w : D} (f : z ⟶ w), (g z).right.left.hom ≫ markedCurveTotalMap (φ f) =
        markedCurveTotalMap (φ₂ f) ≫ (g w).right.left.hom := by
  have arr {z w : D} (f : z ⟶ w) := (g z).arrow (g w) (φ₁ f) (φ₂ f) (b.map f) (b₁ f) (b₂ f)
  let φ {z w : D} (f : z ⟶ w) := (arr f).choose
  have hφ {z w : D} (f : z ⟶ w) := (arr f).choose_spec.1
  refine ⟨@φ, fun f => (hφ f).1, fun z => ?_, fun {z w t} f f' => ?_, fun f => (hφ f).2.1,
    fun f => (hφ f).2.2⟩
  · refine (arr (𝟙 z)).unique (hφ _) ⟨(b.map_id z).symm, ?_, ?_⟩
    · rw [u₁, markedCurveTotalMap_id, markedCurveTotalMap_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [u₂, markedCurveTotalMap_id, markedCurveTotalMap_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (arr (f ≫ f')).unique (hφ _)
      ⟨(congrArg₂ (· ≫ ·) (hφ f).1 (hφ f').1).trans (b.map_comp f f').symm, ?_, ?_⟩
    · exact curveArrows_comp_square ((congrArg markedCurveTotalMap (c₁ f f')).trans (markedCurveTotalMap_comp _ _))
        (markedCurveTotalMap_comp _ _) (hφ f).2.1 (hφ f').2.1
    · exact curveArrows_comp_square ((congrArg markedCurveTotalMap (c₂ f f')).trans (markedCurveTotalMap_comp _ _))
        (markedCurveTotalMap_comp _ _) (hφ f).2.2 (hφ f').2.2

end HodgeAtoms
