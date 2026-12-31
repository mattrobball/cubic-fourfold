module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api

/-! # An automorphism of a stable map is determined by the automorphism of its curve -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The passage from scheme families to functors of points is faithful. -/
private theorem ofPointedFunctor_faithful (T : Scheme.{u}) (n : ℕ) :
    (MarkedCurveFamily.ofPointedFunctor T n).Faithful := by
  refine ⟨fun {x y} φ ψ h => ?_⟩
  have h2 : yoneda.map φ.hom = yoneda.map ψ.hom := by
    have h3 := congrArg Subtype.val h
    simp only [MarkedCurveFamily.ofPointedFunctor, MarkedCurveFamily.homMk] at h3
    exact congrArg (fun k => k.left.hom) h3
  have h4 : φ.hom = ψ.hom := (inferInstance : (CategoryTheory.yoneda).Faithful).map_injective h2
  exact PointedPrestableFamily.Hom.ext h4

/-- On a pullback-closed class of marked maps, forgetting the map to the target is faithful. -/
theorem forgetfulMorphismOn_faithful {S Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (U : LocallyDiscrete (Over S)ᵒᵖ) :
    (((forgetfulMorphismOn P).app U).toFunctor).Faithful := by
  simp only [forgetfulMorphismOn, forgetfulMorphismApp, Functor.toCatHom_toFunctor]
  refine ⟨fun {x y} φ ψ h => ?_⟩
  have := ofPointedFunctor_faithful U.as.unop.left n
  have h2 := congrArg (ObjectProperty.ι _).map h
  set_option backward.isDefEq.respectTransparency false in
  simp only [ObjectProperty.ι_obj_lift_map] at h2
  simp only [Functor.comp_map] at h2
  have h4 := congrArg (fun k => k.iso.hom) h2
  simp only [Functor.core_map_iso_hom] at h4
  have h5 := Functor.Faithful.map_injective h4
  have h6 := CategoryTheory.Core.hom_ext h5
  have h7 : ULiftHom.down.map φ = ULiftHom.down.map ψ := by
    apply ObjectProperty.hom_ext
    exact h6
  obtain ⟨φ'⟩ := φ
  obtain ⟨ψ'⟩ := ψ
  have h9 : φ' = ψ' := h7
  exact congrArg ULift.up h9

/-- Forgetting the map of a stable marked map is faithful. -/
theorem forgetfulMorphism_faithful {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    (U : LocallyDiscrete (Over S)ᵒᵖ) :
    (((forgetfulMorphism sY n).app U).toFunctor).Faithful :=
  @forgetfulMorphismOn_faithful S Y sY n (stableMapObjectProperty sY n)
    (stableMapObjectProperty_isClosed sY n) U

/-- A lift of the forgetful morphism to the stack of prestable curves over the base is faithful. -/
theorem faithful_of_lift_forgetfulMorphism {B Y : Scheme.{0}} (y : Y ⟶ B) (n : ℕ)
    (p₀ : stableMapSlicePseudofunctor y n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism y n)
    (U : LocallyDiscrete (Over B)ᵒᵖ) : ((p₀.app U).toFunctor).Faithful := by
  have := forgetfulMorphism_faithful y n U
  have hcomp : (((liftStrongTrans.{1} p₀ ≫
      markedCurveStackLiftToFamilies n B).app U).toFunctor).Faithful :=
    Functor.Faithful.of_iso (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp U).symm)
  have hcomp' : (((liftStrongTrans.{1} p₀).app U).toFunctor ⋙
      ((markedCurveStackLiftToFamilies n B).app U).toFunctor).Faithful := hcomp
  have hlift : (((liftStrongTrans.{1} p₀).app U).toFunctor).Faithful :=
    Functor.Faithful.of_comp ((liftStrongTrans.{1} p₀).app U).toFunctor
      ((markedCurveStackLiftToFamilies n B).app U).toFunctor
  refine ⟨fun {a b} φ ψ h => ?_⟩
  have h2 : ((liftStrongTrans.{1} p₀).app U).toFunctor.map (ULiftHom.up.map φ) =
      ((liftStrongTrans.{1} p₀).app U).toFunctor.map (ULiftHom.up.map ψ) := by
    rw [liftStrongTrans_app, catULift_map_map, catULift_map_map, ULiftHom.up_map_down,
      ULiftHom.up_map_down]
    congr 1
  have h4 := congrArg ULiftHom.down.map (hlift.map_injective h2)
  simpa using h4

end HodgeAtoms.Stack
