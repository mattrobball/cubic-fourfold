module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

/-!
# Lifting arrows in total categories
-/

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v₂, u₂}}

/-- Arrows into the source of an arrow with invertible fibre component are the arrows into its
target with a factorization of the base. -/
theorem existsUnique_coGrothendieck_hom {x y z : F.CoGrothendieck} (c : y ⟶ z) [hi : IsIso c.fiber]
    (d : x ⟶ z) (f : x.base ⟶ y.base) (h : f ≫ c.base = d.base) :
    ∃! t : x ⟶ y, t.base = f ∧ t ≫ c = d := by
  let p := Pseudofunctor.CoGrothendieck.forget F
  have hc : p.IsStronglyCartesian c.base c :=
    (Pseudofunctor.CoGrothendieck.isStronglyCartesian_iff_isIso_fiber c).2 hi
  have hd : p.IsHomLift (f ≫ c.base) d := by
    rw [h]
    exact (inferInstance : p.IsHomLift (p.map d) d)
  obtain ⟨t, ⟨ht, htc⟩, hu⟩ := hc.universal_property' (a' := x) f d
  refine ⟨t, ⟨(IsHomLift.eq_of_isHomLift p f t).symm, htc⟩, fun s hs => hu s ⟨?_, hs.2⟩⟩
  rw [← hs.1]
  exact (inferInstance : p.IsHomLift (p.map s) s)

/-- An arrow into the image of an object under a map to a diagram of groupoids is, up to an
isomorphism, the image of an arrow into that object. -/
theorem exists_coGrothendieck_map_lift (α : F ⟶ H) [∀ U, IsGroupoid (H.obj U)]
    (z : F.CoGrothendieck) (y : H.CoGrothendieck)
    (c : y ⟶ (Pseudofunctor.CoGrothendieck.map α).obj z) :
    ∃ (z' : F.CoGrothendieck) (d : z' ⟶ z) (i : y ≅ (Pseudofunctor.CoGrothendieck.map α).obj z'),
      i.hom ≫ (Pseudofunctor.CoGrothendieck.map α).map d = c := by
  let z' : F.CoGrothendieck := ⟨y.base, (F.map c.base.op.toLoc).toFunctor.obj z.fiber⟩
  let d : z' ⟶ z := ⟨c.base, 𝟙 _⟩
  have hd : IsIso ((Pseudofunctor.CoGrothendieck.map α).map d).fiber :=
    (inferInstance : IsGroupoid (H.obj ⟨op y.base⟩)).all_isIso _
  obtain ⟨t, ⟨ht, htc⟩, -⟩ := existsUnique_coGrothendieck_hom
    ((Pseudofunctor.CoGrothendieck.map α).map d) c (𝟙 y.base) (Category.id_comp _)
  have h₁ : IsIso t.base := by
    rw [ht]
    exact (inferInstance : IsIso (𝟙 y.base))
  have h₂ : IsIso t.fiber := (inferInstance : IsGroupoid (H.obj ⟨op y.base⟩)).all_isIso _
  have h₃ : IsIso t := coGrothendieck_hom_isIso_of_components t
  exact ⟨z', d, asIso t, htc⟩

end HodgeAtoms.Stack
