module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_strongly_cartesian_comp_forget
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullComp_hom_app
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullId

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open scoped Bicategory

noncomputable section

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

universe w w' v₁ u₁

namespace HodgeAtoms.Nodes.def.stack_layer.slice_extension
open HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}}

namespace SliceExtension

variable {T T' T'' : C}




@[simp] lemma mk_g (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) : (SliceExtension.g (mk g x)) = g := rfl


@[blueprint "HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta'"]
lemma mk_eta' (a : (totalProj F).Fiber T) {g : T ⟶ S} (h : (SliceExtension.g a) = g) : mk g (h ▸ ((SliceExtension.base_eq a).symm ▸ a.1.fiber)) = a := by
  subst h
  exact mk_eta a


@[simp, blueprint "HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.id_val"]
lemma id_val (a : (totalProj F).Fiber T) : (𝟙 a : a ⟶ a).1 = 𝟙 a.1 := rfl



/-- The underlying morphism of `eqToHom e` in the strict fibre of
`totalProj F` is the equality morphism on underlying objects. -/
lemma eqToHom_val {a b : (totalProj F).Fiber T} (e : a = b) :
    (eqToHom e).1 = eqToHom (congrArg (fun a => a.1) e) := by subst e; rfl


/-! ### Pullback along `h : T' ⟶ T` -/

instance totalProj_isFibered : (totalProj F).IsFibered :=
  IsFibered.of_exists_isStronglyCartesian (p := totalProj F) fun a _ h => by
    let f : Over.mk (h ≫ a.base.hom) ⟶ a.base := Over.homMk h rfl
    let lift := CategoryTheory.Pseudofunctor.CoGrothendieck.cartesianLift a.fiber f
    have hLift : IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget F)
        ((Pseudofunctor.CoGrothendieck.forget F).map lift) lift :=
      isStronglyCartesian_homCartesianLift a.fiber f
    exact ⟨_, lift, isStronglyCartesian_comp_forget (Pseudofunctor.CoGrothendieck.forget F) lift⟩

-- Present the library lift at the target's strict-fibre representative,
-- then transport its codomain back to the original object.
set_option quotPrecheck false in
local notation "cartesianLift[" h ", " a "]" =>
  (let f : Over.mk (h ≫ g a) ⟶ Over.mk (g a) := Over.homMk h rfl
   let x : F.obj ⟨op (Over.mk (g a))⟩ := (base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))





lemma eqToHom_cart {h h' : T' ⟶ T} (e : h = h') (a : (totalProj F).Fiber T) :
    eqToHom (by rw [e]) ≫ cartesianLift[h', a] = cartesianLift[h, a] := by subst e; simp






@[simp] lemma pullId_inv_app (a : (totalProj F).Fiber T) : (pullId T).inv.app a = (pullIdApp a).inv := rfl





@[reassoc]
lemma pullComp_hom_fac (h : T' ⟶ T) (h' : T'' ⟶ T') (a : (totalProj F).Fiber T) :
    ((pullComp h h').hom.app a).1 ≫ cartesianLift[h', (pull h).obj a] ≫ cartesianLift[h, a] = cartesianLift[h' ≫ h, a] := by
  simpa only [pullComp_hom_app] using pullCompComponent_hom_fac h h' a

/-! ### The three coherence axioms, componentwise -/





end SliceExtension

end HodgeAtoms.Nodes.def.stack_layer.slice_extension
