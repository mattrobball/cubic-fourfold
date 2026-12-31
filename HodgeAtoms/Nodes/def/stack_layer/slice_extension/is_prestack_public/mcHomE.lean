module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.Tactic.Lemma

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




-- Transport the library lift's codomain from the strict-fibre representative.



/-- The component at `M` of `mapComp'` of the slice extension, as a morphism of fibres. -/
def mcHomE {T T' T'' : C} (p : T' ⟶ T) (q : T'' ⟶ T') (pq : T'' ⟶ T) (h : q ≫ p = pq)
    (M : ((totalProj F).Fiber T)) : (pull pq).obj M ⟶ (pull q).obj ((pull p).obj M) :=
  ((sliceExtension F).mapComp' p.op.toLoc q.op.toLoc pq.op.toLoc
    (by subst h; rfl)).hom.toNatTrans.app M





section SlicePullbacks






/-!
The inverse comparison, followed by the canonical Grothendieck Cartesian lift of `x₁`
along `f₁`, is the canonical lift of the strict-fibre object
`SliceExtension.mk w₁ x₁` along `f₁.left`.
-/





end SlicePullbacks












end Dictionary



end HodgeAtoms.Stack
