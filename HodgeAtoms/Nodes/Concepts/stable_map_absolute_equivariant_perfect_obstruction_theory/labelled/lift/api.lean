module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

public section
open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory
namespace HodgeAtoms
universe w z
set_option backward.isDefEq.respectTransparency false

/-- With groupoid fibres, a diagram in the covariant construction gives
labelled arrows on any chosen representatives of its objects. The labelled
arrows can be tested by applying the section functor. -/
theorem liftLabelledDiagram {B : Type*} [Category* B] (P : LocallyDiscrete B ⥤ᵖ Cat.{w,z})
    [∀ b, IsGroupoid (P.obj b)] {D : Type*} [Category* D]
    (T : Dᵒᵖ ⥤ P.Grothendieck) (X : D → LabelledTotal P)
    (e : ∀ x, (grothSectionFunctor P (unopUnop B)).obj (op (X x)) = T.obj (op x)) :
    let L := grothSectionFunctor P (unopUnop B)
    ∃ c : ∀ {x y : D}, (x ⟶ y) → (X x ⟶ X y),
      (∀ x, c (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g) ∧
      ∀ {x y} (f : x ⟶ y) (k : X x ⟶ X y), c f = k ↔
        L.map k.op ≫ eqToHom (e x) = eqToHom (e y) ≫ T.map f.op := by
  intro L
  have uniqueLift (x y : D) (f : x ⟶ y) :
      ∃! k : X x ⟶ X y, L.map k.op ≫ eqToHom (e x) = eqToHom (e y) ≫ T.map f.op := by
    let b := eqToHom (e y) ≫ T.map f.op ≫ eqToHom (e x).symm
    obtain ⟨m, ⟨_, hm⟩, hu⟩ := grothSectionFunctor_existsUnique_map P (unopUnop B)
      (z := X x) (z' := X y) b.base.op b ((Category.comp_id _).trans (Category.id_comp _).symm)
    change L.map m.op = b at hm
    refine ⟨m, ?_, ?_⟩
    · change L.map m.op ≫ eqToHom (e x) = _
      rw [hm]
      simp [b]
    intro k hk
    have h : L.map k.op = b := by
      apply (cancel_mono (eqToHom (e x))).mp
      rw [hk]
      simp [b]
    exact hu k ⟨congrArg (fun t => t.base.op) h, h⟩
  choose c hc using fun x y f => (uniqueLift x y f).exists
  refine ⟨fun {x y} f => c x y f, ?_, ?_, ?_⟩
  · intro x
    exact (uniqueLift x x (𝟙 x)).unique (hc x x _) (by simp)
  · intro x y z f g
    apply (uniqueLift x z (f ≫ g)).unique (hc x z _)
    rw [op_comp, L.map_comp, Category.assoc, hc, ← Category.assoc, hc, Category.assoc,
      op_comp, T.map_comp]
  · intro x y f k
    exact ⟨fun h => h ▸ hc x y f, (uniqueLift x y f).unique (hc x y f)⟩
end HodgeAtoms
