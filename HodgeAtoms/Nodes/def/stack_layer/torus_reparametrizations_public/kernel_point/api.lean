module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.refinement_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonObj

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}}

/-- The sections of the kernel of a refinement of split tori are represented, over every test
object, by a finite object over it. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.exists_kernel_point"]
theorem TorusReparametrizations.exists_kernel_point {T : Grp (Over S)}
    {i j : TorusReparametrizations T} (a : i ⟶ j) (W : Over S) :
    ∃ (V : Over S) (pr : V ⟶ W) (κ : j.presheaf.obj (op V)), IsFinite pr.left ∧
      ((TorusReparametrizations.refine a).app (op V)).hom κ = 1 ∧
      ∀ (V' : Over S) (g : V' ⟶ W) (k : j.presheaf.obj (op V')),
        ((TorusReparametrizations.refine a).app (op V')).hom k = 1 →
          ∃ h : V' ⟶ V, h ≫ pr = g ∧ (j.presheaf.map h.op).hom κ = k := by
  have hri : TauCeti.GroupScheme.IsIsogeny (a.unop.hom.left ≫ i.unop.obj.hom) := by
    have h : a.unop.hom.left ≫ i.unop.obj.hom = j.unop.obj.hom := Over.w a.unop.hom
    rw [h]
    exact j.unop.property.2
  have hr : TauCeti.GroupScheme.IsIsogeny a.unop.hom.left :=
    IsSplitTorusOver.isIsogeny_of_comp j.unop.property.1 i.unop.property.1 a.unop.hom.left
      i.unop.obj.hom i.unop.property.2 hri
  have hfin : IsFinite a.unop.hom.left.hom.hom.left := hr.isFinite
  let r : j.unop.obj.left.X ⟶ i.unop.obj.left.X := a.unop.hom.left.hom.hom
  let e : W ⟶ i.unop.obj.left.X := 1
  let π0 := pullback.fst e.left r.left
  let V : Over S := Over.mk (π0 ≫ W.hom)
  let pr : V ⟶ W := Over.homMk π0 rfl
  let κ : V ⟶ j.unop.obj.left.X := Over.homMk (pullback.snd e.left r.left) (by
    change pullback.snd e.left r.left ≫ j.unop.obj.left.X.hom = π0 ≫ W.hom
    rw [← Over.w r, ← Category.assoc, ← pullback.condition, Category.assoc]
    exact congrArg (π0 ≫ ·) (Over.w e))
  have hκ : κ ≫ r = 1 := by
    have h1 : κ ≫ r = pr ≫ e := Over.OverMorphism.ext pullback.condition.symm
    rw [h1]
    exact MonObj.comp_one pr
  refine ⟨V, pr, κ, ?_, hκ, fun V' g k hk => ?_⟩
  · change IsFinite π0
    have : IsFinite r.left := hfin
    infer_instance
  · change V' ⟶ j.unop.obj.left.X at k
    change k ≫ r = 1 at hk
    have hsq : g.left ≫ e.left = k.left ≫ r.left := by
      have h1 : g ≫ e = k ≫ r := (MonObj.comp_one g).trans hk.symm
      exact congrArg CommaMorphism.left h1
    let h : V' ⟶ V := Over.homMk (pullback.lift g.left k.left hsq) (by
      change pullback.lift g.left k.left hsq ≫ π0 ≫ W.hom = V'.hom
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w g)
    refine ⟨h, Over.OverMorphism.ext (pullback.lift_fst _ _ _), ?_⟩
    change h ≫ κ = k
    exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)

/-- The kernel representing object of a refinement of split tori can be chosen finite, flat and
locally of finite presentation over the test object. -/
@[blueprint "HodgeAtoms.TorusReparametrizations.exists_kernel_point_flat"]
theorem TorusReparametrizations.exists_kernel_point_flat {T : Grp (Over S)}
    {i j : TorusReparametrizations T} (a : i ⟶ j) (W : Over S) :
    ∃ (V : Over S) (pr : V ⟶ W) (κ : j.presheaf.obj (op V)), IsFinite pr.left ∧ Flat pr.left ∧
      LocallyOfFinitePresentation pr.left ∧
      ((TorusReparametrizations.refine a).app (op V)).hom κ = 1 ∧
      ∀ (V' : Over S) (g : V' ⟶ W) (k : j.presheaf.obj (op V')),
        ((TorusReparametrizations.refine a).app (op V')).hom k = 1 →
          ∃ h : V' ⟶ V, h ≫ pr = g ∧ (j.presheaf.map h.op).hom κ = k := by
  have hri : TauCeti.GroupScheme.IsIsogeny (a.unop.hom.left ≫ i.unop.obj.hom) := by
    have h : a.unop.hom.left ≫ i.unop.obj.hom = j.unop.obj.hom := Over.w a.unop.hom
    rw [h]
    exact j.unop.property.2
  have hr : TauCeti.GroupScheme.IsIsogeny a.unop.hom.left :=
    IsSplitTorusOver.isIsogeny_of_comp j.unop.property.1 i.unop.property.1 a.unop.hom.left
      i.unop.obj.hom i.unop.property.2 hri
  have hfin : IsFinite a.unop.hom.left.hom.hom.left := hr.isFinite
  let r : j.unop.obj.left.X ⟶ i.unop.obj.left.X := a.unop.hom.left.hom.hom
  have hflat_r : Flat r.left := hr.flat
  have hlfp_i : LocallyOfFinitePresentation i.unop.obj.left.X.hom :=
    i.unop.property.1.locallyOfFinitePresentation
  have hlfp_r : LocallyOfFinitePresentation r.left := by
    haveI : LocallyOfFinitePresentation (r.left ≫ i.unop.obj.left.X.hom) := by
      rw [Over.w r]
      exact j.unop.property.1.locallyOfFinitePresentation
    haveI : LocallyOfFinitePresentation i.unop.obj.left.X.hom := hlfp_i
    haveI : LocallyOfFiniteType i.unop.obj.left.X.hom := inferInstance
    exact locallyOfFinitePresentation_of_comp r.left i.unop.obj.left.X.hom
  let e : W ⟶ i.unop.obj.left.X := 1
  let π0 := pullback.fst e.left r.left
  let V : Over S := Over.mk (π0 ≫ W.hom)
  let pr : V ⟶ W := Over.homMk π0 rfl
  let κ : V ⟶ j.unop.obj.left.X := Over.homMk (pullback.snd e.left r.left) (by
    change pullback.snd e.left r.left ≫ j.unop.obj.left.X.hom = π0 ≫ W.hom
    rw [← Over.w r, ← Category.assoc, ← pullback.condition, Category.assoc]
    exact congrArg (π0 ≫ ·) (Over.w e))
  have hκ : κ ≫ r = 1 := by
    have h1 : κ ≫ r = pr ≫ e := Over.OverMorphism.ext pullback.condition.symm
    rw [h1]
    exact MonObj.comp_one pr
  refine ⟨V, pr, κ, ?_, ?_, ?_, hκ, fun V' g k hk => ?_⟩
  · change IsFinite π0
    have : IsFinite r.left := hfin
    infer_instance
  · change Flat π0
    have : Flat r.left := hflat_r
    infer_instance
  · change LocallyOfFinitePresentation π0
    have : LocallyOfFinitePresentation r.left := hlfp_r
    infer_instance
  · change V' ⟶ j.unop.obj.left.X at k
    change k ≫ r = 1 at hk
    have hsq : g.left ≫ e.left = k.left ≫ r.left := by
      have h1 : g ≫ e = k ≫ r := (MonObj.comp_one g).trans hk.symm
      exact congrArg CommaMorphism.left h1
    let h : V' ⟶ V := Over.homMk (pullback.lift g.left k.left hsq) (by
      change pullback.lift g.left k.left hsq ≫ π0 ≫ W.hom = V'.hom
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w g)
    refine ⟨h, Over.OverMorphism.ext (pullback.lift_fst _ _ _), ?_⟩
    change h ≫ κ = k
    exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)

end HodgeAtoms
