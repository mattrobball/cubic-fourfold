module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleFiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentHomColimitChartDescent

public section

open CategoryTheory Opposite Stacks.SheafOfModules

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- After restriction along a cocontinuous functor with surjective scalar maps,
the restrictions of the unit sections still determine maps out of a pullback. -/
@[blueprint "pullback_restriction_unit_ext"]
theorem pullbackRestriction_unit_ext
    {C D E : Type*} [Category C] [Category D] [Category E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {i : C ⥤ D} [i.IsContinuous J K] {r : E ⥤ D} [r.IsContinuous H K] [r.IsCocontinuous H K]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}} {B : Sheaf H RingCat.{w}}
    (α : R ⟶ (i.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    (β : B ⟶ (r.sheafPushforwardContinuous RingCat.{w} H K).obj S)
    (hβ : ∀ Y : E, Function.Surjective (β.hom.app (op Y)))
    {L : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S}
    (a : L ⊣ SheafOfModules.pushforward α)
    (N : SheafOfModules.{w} R) {P : SheafOfModules.{w} B}
    (b c : (SheafOfModules.pushforward β).obj (L.obj N) ⟶ P)
    (h : ∀ (Y : E) (U : C) (f : r.obj Y ⟶ i.obj U) (x : N.val.obj (op U)),
      let y := (L.obj N).val.map f.op ((a.unit.app N).val.app (op U) x)
      b.val.app (op Y) y = c.val.app (op Y) y) :
    b = c := by
  let M := L.obj N
  let T := unitSectionFamily α a N
  have hepi : Epi (localSpan M T).ι := epi_localSpan_unitSectionFamily α a N
  ext X z
  have hcov : spanSieve M T (X := r.op.obj X) z ∈ K (r.obj X.unop) :=
    spanSieve_mem_of_epi_ι (N := M) (T := T) (X := r.op.obj X) z
  refine val_app_eq_of_isSeparated b c (W := X) z (r.cover_lift H K hcov) ?_
  intro Y f hf
  have hm : M.val.map (r.map f).op z ∈ (spanSubmodule M T).obj (op (r.obj Y)) := hf
  let eqOn := fun y : M.val.obj (op (r.obj Y)) =>
    (b.val.app (op Y)).hom y = (c.val.app (op Y)).hom y
  change eqOn (M.val.map (r.map f).op z)
  refine Submodule.span_induction (p := fun y _ => eqOn y) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨Z, g, _, ⟨U, l, t, rfl⟩, rfl⟩
    rw [← M.val.map_comp_apply]
    simpa only [op_comp, Quiver.Hom.op_unop] using h Y U (g.unop ≫ l) t
  · exact (map_zero (b.val.app (op Y)).hom).trans (map_zero (c.val.app (op Y)).hom).symm
  · intro x y _ _ hx hy
    exact (map_add (b.val.app (op Y)).hom x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add (c.val.app (op Y)).hom x y).symm)
  · intro s x _ hx
    obtain ⟨t, ht⟩ := hβ Y s
    change (β.hom.app (op Y)) t = s at ht
    rw [← ht]
    let x' : ((SheafOfModules.pushforward β).obj M).val.obj (op Y) := x
    exact ((b.val.app (op Y)).hom.map_smul t x').trans
      ((congrArg (fun y : P.val.obj (op Y) => t • y) hx).trans
        ((c.val.app (op Y)).hom.map_smul t x').symm)

end HodgeAtoms.Stack
