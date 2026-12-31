module

public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_loop_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_pull

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "v[" T ", " U "]" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
/-- The positive label is the pointed symmetry covering inverse translation. -/
theorem bigJFixed_loop_labelled (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (l : X.val ⟶ (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α),
    let L := Pseudofunctor.CoGrothendieck.map l
    let F := fun x : X.val.CoGrothendieck => (L.obj x).fiber.obj.of.obj
    let d := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let A := fun x : X.val.CoGrothendieck => MarkedCurveSections.familyOf
      (n := n) (T := x.base.left) (((α ≫ d).app ⟨v[T, x.base]⟩).toFunctor.obj x.fiber)
    ∃ E : ∀ x : X.val.CoGrothendieck, (x.base ⟶ T.X) → ((F x).curve ≅ (F x).curve),
      (∀ x g, (E x g).hom.hom ≫ (F x).map = (F x).map ≫
        ((TargetPresheafAction.ofModObj T Y.over).act x.base g⁻¹).hom) ∧
      (∀ x, (E x 1).hom.hom = 𝟙 _) ∧
      (∀ {x z : X.val.CoGrothendieck} (h : x ⟶ z) (g : z.base ⟶ T.X),
        (E x (h.base ≫ g)).hom.hom ≫
            markedMapTotalCurveMap (degreeStableMapProperty Y n β) (L.map h) =
          markedMapTotalCurveMap (degreeStableMapProperty Y n β) (L.map h) ≫ (E z g).hom.hom) ∧
      ∀ x g, ∃ τ : (A x).space.left.obj ≅ yoneda.obj (F x).curve.total,
        τ.hom ≫ yoneda.map (F x).curve.toBase = (A x).space.hom.hom ∧
        (∀ j, ((A x).marking j).hom ≫ τ.hom = yoneda.map ((F x).curve.marking j)) ∧
        HodgeAtoms.markedCurveTotalMap
          (bigJFixed_label_loop x.base x.fiber g (Y := markedCurveStack n) (α ≫ d)) ≫ τ.hom =
          τ.hom ≫ yoneda.map (E x g).hom.hom := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α l hl L F d A
  obtain ⟨E,he,hu,hn,hφ⟩ := bigJFixed_label_family Y T hT n β α l hl (𝟙 T)
  refine ⟨fun x g => E x g⁻¹,fun x g => ?_,fun x => ?_,fun {x z} h g => ?_,fun x g => ?_⟩
  · have h := he x g⁻¹
    rw [show g⁻¹ ≫ ((𝟙 T : T ⟶ T)).hom.hom = g⁻¹ from Category.comp_id _] at h
    exact h
  · dsimp only
    rw [inv_one]
    exact hu x
  · dsimp only
    rw [show (h.base ≫ g)⁻¹ = h.base ≫ g⁻¹ from
      (map_inv ((yonedaGrp.obj T).map h.base.op).hom g).symm]
    exact hn h _
  · let G := yonedaGrp.obj T
    let y := (α.app ⟨v[T, x.base]⟩).toFunctor.obj x.fiber
    have obj : (L.obj x).fiber = y :=
      eq_of_heq (bigJFixed_arrow_congr (trivialCoherentAction (yonedaGrp.obj T) X.val).restrict
        (degreeStableMapCoherentAction Y T hT n β).restrict l
        (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) hl (𝟙 x : x ⟶ x).base.op.toLoc
        (x := x.fiber) (z := x.fiber) (x' := x.fiber) (z' := x.fiber) HEq.rfl HEq.rfl
        (𝟙 x : x ⟶ x).fiber (𝟙 x : x ⟶ x).fiber HEq.rfl).2.1
    obtain ⟨t,hb,hm,ht⟩ := bigJFixed_label_loop_total Y T hT n β α x.base x.fiber
    have h := hφ x g⁻¹
    rw [show g⁻¹ ≫ ((𝟙 T : T ⟶ T)).hom.hom = g⁻¹ from Category.comp_id _,inv_inv] at h
    dsimp only
    generalize hh : (E x g⁻¹).hom.hom = e at h ⊢
    clear hh
    revert h
    revert e
    dsimp only [F,L]
    unfold L at obj
    rw [obj]
    intro e h
    rw [eq_of_heq h]
    exact ⟨t,hb,hm,ht g⟩
end HodgeAtoms
