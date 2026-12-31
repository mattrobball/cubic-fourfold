module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂ w₃ x₁ x₂ x₃

variable {C : Type u₁} [Category.{v₁} C] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]
  {E E' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₁, x₁}} (φ : E ⟶ E')
  {G : Pseudofunctor (LocallyDiscrete C₂ᵒᵖ) Cat.{w₂, x₂}}
  {H : Pseudofunctor (LocallyDiscrete C₃ᵒᵖ) Cat.{w₃, x₃}}
  {b : E'.CoGrothendieck ⥤ H.CoGrothendieck} {a : E.CoGrothendieck ⥤ G.CoGrothendieck}
  {t : G.CoGrothendieck ⥤ H.CoGrothendieck} (τ : map φ ⋙ b ≅ a ⋙ t)

/-- A comparison along a map of total categories, read at an object of a fibre. -/
theorem fiberComparison_iso {T : C} (x : E.obj ⟨op T⟩) :
    ∃ c : b.obj ((ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj x)) ≅ t.obj (a.obj ((ι E T).obj x)),
      c.hom = τ.hom.app ((ι E T).obj x) ∧ c.inv = τ.inv.app ((ι E T).obj x) :=
  ⟨τ.app ((ι E T).obj x), rfl, rfl⟩

/-- Naturality of a comparison at an arrow of a fibre. -/
theorem fiberComparison_natural {T : C} {x y : E.obj ⟨op T⟩} (k : x ⟶ y) :
    b.map ((ι E' T).map ((φ.app ⟨op T⟩).toFunctor.map k)) ≫ τ.hom.app ((ι E T).obj y) =
      τ.hom.app ((ι E T).obj x) ≫ t.map (a.map ((ι E T).map k)) :=
  (congrArg (fun r => b.map r ≫ τ.hom.app ((ι E T).obj y))
    (coGrothendieck_map_ι_map φ T k).symm).trans (τ.hom.naturality ((ι E T).map k))

/-- Naturality of a comparison at an arrow over a map of the base. -/
theorem overComparison_natural {T' T : C} (f : T' ⟶ T) {x : E.obj ⟨op T'⟩} {y : E.obj ⟨op T⟩}
    (k : x ⟶ (E.map f.op.toLoc).toFunctor.obj y) :
    b.map (⟨f, (φ.app ⟨op T'⟩).toFunctor.map k ≫ (φ.naturality f.op.toLoc).hom.toNatTrans.app y⟩ :
        (ι E' T').obj ((φ.app ⟨op T'⟩).toFunctor.obj x) ⟶
          (ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj y)) ≫ τ.hom.app ((ι E T).obj y) =
      τ.hom.app ((ι E T').obj x) ≫
        t.map (a.map (⟨f, k⟩ : (ι E T').obj x ⟶ (ι E T).obj y)) :=
  τ.hom.naturality (⟨f, k⟩ : (ι E T').obj x ⟶ (ι E T).obj y)

/-- Naturality of the inverse of a comparison at the canonical arrow over a map of the base. -/
theorem overComparison_inv_natural {T' T : C} (f : T' ⟶ T) (y : E.obj ⟨op T⟩) :
    t.map (a.map (⟨f, 𝟙 ((E.map f.op.toLoc).toFunctor.obj y)⟩ :
        (ι E T').obj ((E.map f.op.toLoc).toFunctor.obj y) ⟶ (ι E T).obj y)) ≫
        τ.inv.app ((ι E T).obj y) =
      τ.inv.app ((ι E T').obj ((E.map f.op.toLoc).toFunctor.obj y)) ≫
        b.map (⟨f, (φ.naturality f.op.toLoc).hom.toNatTrans.app y⟩ :
          (ι E' T').obj ((φ.app ⟨op T'⟩).toFunctor.obj ((E.map f.op.toLoc).toFunctor.obj y)) ⟶
            (ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj y)) := by
  have h : (φ.app ⟨op T'⟩).toFunctor.map (𝟙 ((E.map f.op.toLoc).toFunctor.obj y)) ≫
      (φ.naturality f.op.toLoc).hom.toNatTrans.app y =
        (φ.naturality f.op.toLoc).hom.toNatTrans.app y :=
    (congrArg (· ≫ (φ.naturality f.op.toLoc).hom.toNatTrans.app y)
      ((φ.app ⟨op T'⟩).toFunctor.map_id _)).trans (Category.id_comp _)
  exact (τ.inv.naturality (⟨f, 𝟙 ((E.map f.op.toLoc).toFunctor.obj y)⟩ :
    (ι E T').obj ((E.map f.op.toLoc).toFunctor.obj y) ⟶ (ι E T).obj y)).trans
    (congrArg (fun k => τ.inv.app ((ι E T').obj ((E.map f.op.toLoc).toFunctor.obj y)) ≫
      b.map (⟨f, k⟩ : (ι E' T').obj ((φ.app ⟨op T'⟩).toFunctor.obj
        ((E.map f.op.toLoc).toFunctor.obj y)) ⟶ (ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj y))) h)

end HodgeAtoms.Stack
