module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_hom_lift_of_comp_forget

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

set_option linter.style.haveILetI false

noncomputable section

set_option maxHeartbeats 2000000

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-! ### Morphisms of the Grothendieck construction with a given base -/

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}




end CoGroth

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Dictionary

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

/-- The inclusion of the fibre `F(T, g)` into the fibre of the slice extension over `T`,
`x ↦ (g, x)`. -/
def inclFibre (T : C) (g : T ⟶ S) : F.obj ⟨op (Over.mk g)⟩ ⥤ (totalProj F).Fiber T :=
  Fiber.inducedFunctor (p := totalProj F) (F := Pseudofunctor.CoGrothendieck.ι F (Over.mk g)) (by
    change (Pseudofunctor.CoGrothendieck.ι F (Over.mk g)) ⋙
      (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S) = _
    rw [← Functor.assoc, Pseudofunctor.CoGrothendieck.comp_const] <;> rfl)

instance inclFibre_faithful (T : C) (g : T ⟶ S) : (inclFibre (F := F) T g).Faithful where
  map_injective {x y} u v h :=
    (Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g))).map_injective
      (Fiber.hom_ext (show ((inclFibre T g).map u).1 = ((inclFibre T g).map v).1 from
        congrArg Subtype.val h))

instance inclFibre_full (T : C) (g : T ⟶ S) : (inclFibre (F := F) T g).Full where
  map_surjective {x y} φ := by
    let G := Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const F (Over.mk g))
    let ψ : G.obj x ⟶ G.obj y := ⟨φ.1, isHomLift_of_comp_forget
      (Pseudofunctor.CoGrothendieck.forget F) (a := ⟨Over.mk g, x⟩) (b := ⟨Over.mk g, y⟩)
      (𝟙 (Over.mk g)) φ.1 φ.2⟩
    obtain ⟨u, hu⟩ := G.map_surjective ψ
    exact ⟨u, SliceExtension.hom_ext (congrArg (fun f => Fiber.fiberInclusion.map f) hu)⟩

-- Transport the library lift's codomain from the strict-fibre representative.








section SlicePullbacks






/-!
The inverse comparison, followed by the canonical Grothendieck Cartesian lift of `x₁`
along `f₁`, is the canonical lift of the strict-fibre object
`SliceExtension.mk w₁ x₁` along `f₁.left`.
-/





end SlicePullbacks












end Dictionary



end HodgeAtoms.Stack
