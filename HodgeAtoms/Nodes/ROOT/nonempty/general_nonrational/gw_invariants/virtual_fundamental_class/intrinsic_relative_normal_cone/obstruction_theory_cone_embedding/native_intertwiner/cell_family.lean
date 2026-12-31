module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_cells

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {A B B' E : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  (α : A ⟶ B) (β : B ⟶ E) (α' : A ⟶ B') (β' : B' ⟶ E) (i : α ≫ β ≅ α' ≫ β')

/-- A comparison between two composites gives a natural family of arrows between the values of the
composite functors on total categories. -/
theorem exists_cellFamily :
    ∃ κ : ∀ y : A.CoGrothendieck, (map β).obj ((map α).obj y) ⟶ (map β').obj ((map α').obj y),
      (∀ y, HEq (κ y) ((coGrothendieckMapIso i).hom.app y)) ∧
      ∀ {y z : A.CoGrothendieck} (k : y ⟶ z),
        (map β).map ((map α).map k) ≫ κ z = κ y ≫ (map β').map ((map α').map k) :=
  ⟨fun y => (coGrothendieckMapIso i).hom.app y, fun _ => HEq.rfl,
    fun k => coGrothendieckMapIso_naturality_comp α β α' β' i k⟩

/-- Inside a composite, the comparison may be replaced by its named family. -/
theorem comp_cellFamily
    {κ : ∀ y : A.CoGrothendieck, (map β).obj ((map α).obj y) ⟶ (map β').obj ((map α').obj y)}
    (hκ : ∀ y, HEq (κ y) ((coGrothendieckMapIso i).hom.app y)) {u : A.CoGrothendieck}
    {o₁ o₂ o₃ : E.CoGrothendieck} {m : o₁ ⟶ o₃} (t : o₁ ⟶ o₂)
    (g : o₂ ⟶ (map β).obj ((map α).obj u)) (f : (map β').obj ((map α').obj u) ⟶ o₃)
    (h : m = t ≫ g ≫ (coGrothendieckMapIso i).hom.app u ≫ f) : m = t ≫ g ≫ κ u ≫ f :=
  h.trans (congrArg (fun k => t ≫ g ≫ k ≫ f) (eq_of_heq (hκ u)).symm)

end HodgeAtoms.Stack
