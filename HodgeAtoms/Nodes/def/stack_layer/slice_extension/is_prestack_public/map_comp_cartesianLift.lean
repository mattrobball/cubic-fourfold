module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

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

/-- The image of a fibre morphism `u` under the fibre inclusion of the fibre over `X`,
followed by the chosen Cartesian lift of `f` at `y`, is the Grothendieck morphism with
base `f` and fibre `u`. -/
lemma ι_map_comp_cartesianLift {X Y : B} (f : X ⟶ Y) {a : G.obj ⟨op X⟩} {y : G.obj ⟨op Y⟩}
    (u : a ⟶ (G.map f.op.toLoc).toFunctor.obj y) :
    (ι G X).map u ≫ cartesianLift y f = (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Y, y⟩) f u) := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · exact Category.id_comp f
  · change (u ≫ (G.mapId _).inv.toNatTrans.app _) ≫ (G.map (𝟙 X).op.toLoc).toFunctor.map (𝟙 _) ≫
      (G.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app y = _
    simp [G.mapComp_id_right_inv_app, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
    rfl



end CoGroth


section Dictionary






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
