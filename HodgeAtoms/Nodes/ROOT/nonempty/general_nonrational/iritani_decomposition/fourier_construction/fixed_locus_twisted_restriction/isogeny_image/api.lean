module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import Mathlib.CategoryTheory.EssentialImage
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_lift

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u v r w z

set_option backward.isDefEq.respectTransparency false in
/-- A coherent fixing for a restricted action exists on precisely the objects
admitting a fixing for the original action with the composite label map. -/
theorem bigJFixed_fixed_image {C : Type u} [Category.{v} C]
    {G H B : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (σ : B ⟶ H)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    (HomotopyFixedFiber.evaluateToFiber σ (A.restrictGroup ρ) U).essImage =
      (HomotopyFixedFiber.evaluateToFiber (σ ≫ ρ) A U).essImage := by
  let K := Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  let J := grothendieckPrecomp K A.action
  let R := A.restrictGroup ρ
  let E := HomotopyFixedFiber.evaluateToFiber σ R U
  let E' := HomotopyFixedFiber.evaluateToFiber (σ ≫ ρ) A U
  let L := HomotopyFixedFiber.inclusion σ R U
  let M := HomotopyFixedFiber.inclusion (σ ≫ ρ) A U
  have labels : fixedLabelsToAction σ U ⋙ K = fixedLabelsToAction (σ ≫ ρ) U := by
    unfold fixedLabelsToAction K
    rw [Functor.assoc, ← Grothendieck.map_comp_eq, ← Functor.whiskerRight_comp]
  have proj : J ⋙ Pseudofunctor.Grothendieck.forget A.action =
      Pseudofunctor.Grothendieck.forget R.action ⋙ K := by
    exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; simp; rfl)
  have same (x : HomotopyFixedFiber σ R U) (y : HomotopyFixedFiber (σ ≫ ρ) A U)
      (h : L.obj x ⋙ J = M.obj y) : E.obj x = E'.obj y := by
    apply actionFiberInclusion_obj_injective A U
    have hx := Functor.congr_obj ((HomotopyFixedFiber.evaluateToFiber_spec σ R U).trans
      (HomotopyFixedFiber.evaluate_eq_inclusion_comp σ R U)) x
    have hy := Functor.congr_obj ((HomotopyFixedFiber.evaluateToFiber_spec (σ ≫ ρ) A U).trans
      (HomotopyFixedFiber.evaluate_eq_inclusion_comp (σ ≫ ρ) A U)) y
    have hi (a : F.obj ⟨op U⟩) :
        (actionFiberInclusion A U).obj a = J.obj ((actionFiberInclusion R U).obj a) := by
      rfl
    exact (hi _).trans ((congrArg J.obj hx).trans
      ((Functor.congr_obj h (fixedLabelIdentity B U)).trans hy.symm))
  ext a
  constructor
  · rintro ⟨x, hx⟩
    have hl : L.obj x ⋙ Pseudofunctor.Grothendieck.forget R.action = fixedLabelsToAction σ U :=
      Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const σ R U) x
    have hm : (L.obj x ⋙ J) ⋙ Pseudofunctor.Grothendieck.forget A.action =
        fixedLabelsToAction (σ ≫ ρ) U :=
      (congrArg (L.obj x ⋙ ·) proj).trans ((congrArg (· ⋙ K) hl).trans labels)
    let y := HomotopyFixedFiber.mk (σ ≫ ρ) A U _ hm
    have he := same x y (HomotopyFixedFiber.inclusion_obj_mk _ _ _ _ hm).symm
    exact ⟨y, hx.map fun e => eqToIso he.symm ≪≫ e⟩
  · rintro ⟨y, hy⟩
    have hm : M.obj y ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction σ U ⋙ K :=
      (Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const (σ ≫ ρ) A U) y).trans labels.symm
    obtain ⟨l, hl, he⟩ := bigJFixed_lift K A.action (M.obj y) (fixedLabelsToAction σ U) hm
    let x := HomotopyFixedFiber.mk σ R U l hl
    have h := same x y ((congrArg (· ⋙ J) (HomotopyFixedFiber.inclusion_obj_mk σ R U l hl)).trans he)
    exact ⟨x, hy.map fun e => eqToIso h ≪≫ e⟩

end HodgeAtoms
