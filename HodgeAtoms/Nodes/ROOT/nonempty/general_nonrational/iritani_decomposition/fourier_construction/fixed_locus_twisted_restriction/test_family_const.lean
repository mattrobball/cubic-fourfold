module
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import Mathlib.Topology.LocallyConstant.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import Mathlib.AlgebraicGeometry.ResidueField

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- On a stack whose space of points is connected, a family of locally constant functions on
the schemes over the stack, compatible with maps of schemes over the stack, is one constant. -/
theorem bigJFixed_test_family_const {Y : StackInGroupoids.{u}} [ConnectedSpace (StackPoints Y)]
    {β : Type*} (r : ∀ y : Y.toSchPseudofunctor.CoGrothendieck, y.base → β)
    (hom : ∀ (y' y : Y.toSchPseudofunctor.CoGrothendieck) (b : y'.base ⟶ y.base)
      (_ : y'.fiber ≅ (Y.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y.fiber)
      (t : y'.base), r y' t = r y (b t))
    (loc : ∀ y, IsLocallyConstant (r y)) :
    ∃ ρ : β, ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), r y t = ρ := by
  classical
  have fieldPts : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  let objOf (a : StackFieldPoint Y.toSchPseudofunctor) :
      Y.toSchPseudofunctor.CoGrothendieck := ⟨a.S, a.x⟩
  let pt (a : StackFieldPoint Y.toSchPseudofunctor) : a.S :=
    (fieldPts a.isSpecOfField).2.some
  let fieldRank (a : StackFieldPoint Y.toSchPseudofunctor) : β := r (objOf a) (pt a)
  have hInv : ∀ a b, StackPoints.Rel a b → fieldRank a = fieldRank b := by
    intro a b hab
    obtain ⟨L, hL, i, j, ⟨α⟩⟩ := (StackPoints.rel_iff).mp hab
    let l : L := (fieldPts hL).2.some
    have hi : i l = pt a := (fieldPts a.isSpecOfField).1.elim _ _
    have hj : j l = pt b := (fieldPts b.isSpecOfField).1.elim _ _
    let source : Y.toSchPseudofunctor.CoGrothendieck :=
      ⟨L, (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x⟩
    have h1 : r source l = r (objOf a) (i l) := hom source (objOf a) i (Iso.refl _) l
    have h2 : r source l = r (objOf b) (j l) := hom source (objOf b) j α l
    rw [hi] at h1
    rw [hj] at h2
    exact h1.symm.trans h2
  let rk : StackPoints Y → β := StackPoints.lift fieldRank hInv
  have hEval : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      rk (StackPoints.ofObj y.fiber t) = r y t := by
    intro y t
    let a_t : StackFieldPoint Y.toSchPseudofunctor :=
      { S := Spec (y.base.residueField t)
        isSpecOfField := HodgeAtoms.Stack.IsSpecOfField.ofSpec
          (y.base.residueField t) (Field.toIsField _)
        x := (Y.toSchPseudofunctor.map (y.base.fromSpecResidueField t).op.toLoc).toFunctor.obj
          y.fiber }
    have hEq : StackPoints.ofObj y.fiber t = StackPoints.mk a_t := by
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    have h1 : rk (StackPoints.ofObj y.fiber t) = fieldRank a_t := by
      rw [hEq]
      simpa only [rk] using StackPoints.lift_mk fieldRank hInv a_t
    have h2 : fieldRank a_t = r y t := by
      have hh := hom (objOf a_t) y (y.base.fromSpecResidueField t) (Iso.refl _) (pt a_t)
      rw [Scheme.fromSpecResidueField_apply t (pt a_t)] at hh
      exact hh
    exact h1.trans h2
  have hlc : IsLocallyConstant rk := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro ρ
    rw [StackPoints.isOpen_iff_ofScheme]
    intro U p
    let yp : Y.toSchPseudofunctor.CoGrothendieck :=
      ⟨U, (p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)⟩
    have hset : (StackPoints.ofScheme p) ⁻¹' (rk ⁻¹' {ρ}) = r yp ⁻¹' {ρ} := by
      ext t
      change rk (StackPoints.ofScheme p t) = ρ ↔ r yp t = ρ
      rw [StackPoints.ofScheme_eq_ofObj, hEval yp t]
    rw [hset]
    exact (loc yp).isOpen_fiber ρ
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (StackPoints Y))
  refine ⟨rk p₀, fun y t => ?_⟩
  rw [← hEval y t]
  exact hlc.apply_eq_of_preconnectedSpace (StackPoints.ofObj y.fiber t) p₀

end HodgeAtoms.Stack
