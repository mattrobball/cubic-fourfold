module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Arrows of the two pieces of glued families of marked curves, over the same map of bases, glue to
exactly one arrow of the glued families. -/
theorem OneNodeCurveGlued.arrow {T T' : Scheme.{u}} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {X₁ : Family n₁ T} {X₂ : Family n₂ T} {X : Family k T}
    {X₁' : Family n₁ T'} {X₂' : Family n₂ T'} {X' : Family k T'}
    (G : OneNodeCurveGlued i₁ i₂ e (familyOf X₁) (familyOf X₂) (familyOf X))
    (G' : OneNodeCurveGlued i₁ i₂ e (familyOf X₁') (familyOf X₂') (familyOf X'))
    (f₁ : (CoGrothendieck.mk T X₁ : CoGrothendieck (markedCurveStack.{u} n₁)) ⟶ CoGrothendieck.mk T' X₁')
    (f₂ : (CoGrothendieck.mk T X₂ : CoGrothendieck (markedCurveStack.{u} n₂)) ⟶ CoGrothendieck.mk T' X₂')
    (t : T ⟶ T') (h₁ : f₁.base = t) (h₂ : f₂.base = t) :
    ∃! f : (CoGrothendieck.mk T X : CoGrothendieck (markedCurveStack.{u} k)) ⟶ CoGrothendieck.mk T' X',
      f.base = t ∧ G.left.left.hom ≫ markedCurveTotalMap f =
          markedCurveTotalMap f₁ ≫ G'.left.left.hom ∧
        G.right.left.hom ≫ markedCurveTotalMap f = markedCurveTotalMap f₂ ≫ G'.right.left.hom := by
  subst h₁
  obtain ⟨c₁, m₁⟩ := markedCurveTotalMap_cartesian f₁
  obtain ⟨c₂, m₂⟩ := markedCurveTotalMap_cartesian f₂
  rw [h₂] at c₂ m₂
  obtain ⟨θ, ⟨h, hl, hr⟩, u⟩ := G.exists_total f₁.base G' _ _ c₁.w c₂.w (m₁ i₁) (m₂ i₂)
  have c := G.isPullback_total f₁.base G' _ _ θ c₁ c₂ (m₁ i₁) (m₂ i₂) h hl hr
  have mk {A B C D E : SchemePresheaf.{u}} {a : A ⟶ B} {l : B ⟶ C} {b : A ⟶ C} {τ : C ⟶ D}
      {θ' : B ⟶ E} {l' : E ⟶ D} {s : A ⟶ A} (h : a ≫ l = b) (h' : l ≫ τ = θ' ≫ l') :
      b ≫ τ = (a ≫ θ') ≫ l' := by rw [← h, Category.assoc, h', Category.assoc]
  have m : ∀ j, ((familyOf X).marking j).hom ≫ θ =
      yoneda.map f₁.base ≫ ((familyOf X').marking j).hom := by
    intro j
    obtain ⟨r, rfl⟩ := e.surjective j
    rcases r with r | r
    · have a := congrArg InducedCategory.Hom.hom (G.left_mark r)
      have a' := congrArg InducedCategory.Hom.hom (G'.left_mark r)
      refine (mk (s := 𝟙 _) a hl).trans ?_
      rw [m₁, Category.assoc]
      exact congrArg (yoneda.map f₁.base ≫ ·) a'
    · have a := congrArg InducedCategory.Hom.hom (G.right_mark r)
      have a' := congrArg InducedCategory.Hom.hom (G'.right_mark r)
      refine (mk (s := 𝟙 _) a hr).trans ?_
      rw [m₂, Category.assoc]
      exact congrArg (yoneda.map f₁.base ≫ ·) a'
  obtain ⟨f, ⟨hb, hf⟩, uf⟩ := markedCurveTotalMap_existsUnique
    (a := CoGrothendieck.mk T X) (b := CoGrothendieck.mk T' X') f₁.base θ c m
  refine ⟨f, ⟨hb, by rw [hf, hl], by rw [hf, hr]⟩, fun f' ⟨b', l', r'⟩ => uf f' ⟨b', u _ ⟨?_, l', r'⟩⟩⟩
  have w := (markedCurveTotalMap_cartesian f').1.w
  rw [b'] at w
  exact w

end HodgeAtoms
