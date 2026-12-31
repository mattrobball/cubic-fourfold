module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.point_label_cover
public import TauCeti.CategoryTheory.Grothendieck.SingleObj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public section

open CategoryTheory Opposite

universe r v u

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] (H : Cᵒᵖ ⥤ GrpCat.{r})

set_option backward.isDefEq.respectTransparency false in
private lemma section_comp {X Y : Cᵒᵖ} (z : X ⟶ Y) {c : Grothendieck (deloopedPresheaf H)}
    (γ : H.singleObjSection.toFunctor.obj Y ⟶ c) :
    H.singleObjSection.toFunctor.map z ≫ γ =
      (⟨z ≫ γ.base, γ.fiber⟩ : H.singleObjSection.toFunctor.obj X ⟶ c) := by
  refine Grothendieck.ext _ _ rfl ?_
  erw [Grothendieck.comp_fiber, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
    SingleObj.comp_as_mul, eqToHom_singleObj]
  change ((show H.obj c.base from γ.fiber) * (H.map γ.base).hom (1 : H.obj Y)) * 1 * 1 = _
  rw [map_one, mul_one, mul_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- Arrows labelled by sections of a group presheaf factor as a restriction followed by an
automorphism labelled by the section. -/
@[blueprint "delooped_section_factorization"]
theorem sectionFactorization_singleObjSection :
    SectionFactorization H.singleObjSection.toFunctor := by
  rw [sectionFactorization_iff]
  intro V c β
  let γ : H.singleObjSection.toFunctor.obj (op c.base.unop) ⟶ c := ⟨𝟙 c.base, β.fiber⟩
  refine ⟨c.base.unop, β.base.unop, γ, ?_, ?_, ?_⟩
  · rw [section_comp]
    refine Grothendieck.ext _ _ (Category.comp_id _).symm ?_
    erw [SingleObj.comp_as_mul, eqToHom_singleObj]
    exact mul_one (show H.obj c.base from β.fiber)
  · have : IsIso β.fiber := (H.singleObjDiagramIsGroupoid c.base).all_isIso _
    exact inferInstanceAs (IsIso (Grothendieck.isoMk (Iso.refl c.base) (asIso β.fiber)).hom)
  · intro Z' z' γ' h
    rw [section_comp] at h
    subst h
    refine ⟨γ'.base.unop, rfl, ?_⟩
    rw [section_comp]
    refine Grothendieck.ext _ _ (Category.comp_id _).symm ?_
    erw [SingleObj.comp_as_mul, eqToHom_singleObj]
    exact mul_one (show H.obj c.base from γ'.fiber)

end HodgeAtoms.Stack
