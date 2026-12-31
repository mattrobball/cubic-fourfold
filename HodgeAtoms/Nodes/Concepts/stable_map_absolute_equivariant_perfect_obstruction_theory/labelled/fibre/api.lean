module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.unit.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section
open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory
namespace HodgeAtoms
universe u v r w z
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Passing from the restriction of the action to the original
pseudofunctor preserves both the base and the fibre of each arrow,
including the transported target of the fibre arrow. -/
theorem unitLabelledFibreRestriction {C : Type u} [Category.{v} C] (G : Cᵒᵖ ⥤ GrpCat.{r})
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F)
    [∀ b, IsGroupoid (A.action.obj b)] {D : Type*} [Category* D] (R : D ⥤ C)
    (E : Dᵒᵖ ⥤ A.action.Grothendieck)
    (hE : E ⋙ Pseudofunctor.Grothendieck.forget A.action = R.op ⋙ G.singleObjSection.toFunctor) :
    let J := G.singleObjSection.toFunctor
    let P := A.action
    let L := grothSectionFunctor P (unopUnop _)
    ∀ (hF : ∀ b : Cᵒᵖ, IsGroupoid (F.obj ⟨b⟩))
      (m : ∀ x, F.obj ⟨op (R.obj x)⟩)
      (m' : ∀ x, P.obj ⟨J.obj (op (R.obj x))⟩)
      (_hm : ∀ x, HEq (m x) (m' x)),
      let X (x : D) : F.CoGrothendieck := ⟨R.obj x, m x⟩
      let Z (x : D) : LabelledTotal P := ⟨op (J.obj (op (R.obj x))), m' x⟩
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (e : ∀ x, L.obj (op (Z x)) = E.obj (op x))
        (_he : ∀ {x y} (f : x ⟶ y), L.map (c f).op ≫ eqToHom (e x) =
          eqToHom (e y) ≫ E.map f.op),
      ∃ (V : D ⥤ F.CoGrothendieck) (a : ∀ x, V.obj x = X x)
        (i : (coherentActionUnitLabelledDiagram A hF R E hE).val ≅ V),
        (∀ {x y} (f : x ⟶ y),
          let k := eqToHom (a x).symm ≫ V.map f ≫ eqToHom (a y)
          k.base = (c f).base.unop.base.unop ∧
          HEq ((F.map k.base.op.toLoc).toFunctor.obj (m y))
            ((P.map (c f).base.unop.toLoc).toFunctor.obj (m' y)) ∧
          HEq k.fiber (c f).fiber) ∧
        ∀ x, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (R.obj x)) (i.hom.app x) := by
  obtain ⟨P₀, rfl⟩ := A
  intro J P L hF m m' hm
  have h : m' = m := funext fun x => (eq_of_heq (hm x)).symm
  subst m'
  intro X Z c hi hc e he
  obtain ⟨V, a, i, hV, hI⟩ := unitLabelledRestriction G P R E hE hF m c hi hc e he
  refine ⟨V, a, i, ?_, hI⟩
  intro x y f k
  have hk : (labelledTotalInclusion P J).map k = c f := hV f
  rw [← hk]
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms
