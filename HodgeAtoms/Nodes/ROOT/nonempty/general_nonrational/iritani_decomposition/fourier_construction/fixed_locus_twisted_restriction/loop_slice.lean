module

public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_labelled
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_curve_scalar

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_inclusion.api
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "v[" T ", " U "]" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open MarkedCurveSections
local notation "cm(" x ")" => CoGrothendieck.map x

/-- A presentation of a pointed symmetry on which the bundle action has known scalar. -/
abbrev BigJFixedLoopWitness {n : ℕ} {U : Scheme.{0}}
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (C : PointedPrestableFamily U n) (E : C.total ⟶ C.total) (r : Γ(U,⊤)) : Prop :=
  ∃ (y : Family n U) (b : (CoGrothendieck.mk (F := markedCurveStack n) U y) ⟶
      CoGrothendieck.mk U y) (t : (familyOf y).space.left.obj ≅ yoneda.obj C.total),
    b.base = 𝟙 U ∧ t.hom ≫ yoneda.map C.toBase = (familyOf y).space.hom.hom ∧
    (∀ j, ((familyOf y).marking j).hom ≫ t.hom = yoneda.map (C.marking j)) ∧
    HodgeAtoms.markedCurveTotalMap b ≫ t.hom = t.hom ≫ yoneda.map E ∧
    ∀ s, N.carrier.val.map b.op s = gammaSmul' N r s

/-- The pointed symmetries pull back along any family with a natural group parameter. -/
theorem bigJFixed_loop_slice (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (l : X.val ⟶ (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
      {hG : IsGroupoidValued (markedCurveStack.{0} n)}
      {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
      (N : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
      (v : ∀ U : Over S, (U ⟶ T.X) → Γ(U.left,⊤))
      (_ : BigJFixedLabelWeight T X ⟨markedCurveStack n,hG,hS⟩ (α ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose) N v)
      {W Q : Type 1} [Category.{0} W] [Category.{0} Q] (w : Q ⥤ W)
      (D : W ⥤ X.val.CoGrothendieck)
      (g : ∀ z, (D.obj z).base ⟶ T.X)
      (_ : ∀ {z u} (f : z ⟶ u), (D.map f).base ≫ g u = g z)
      (_ : ∀ z, g (w.obj z) = 1),
    let J := D ⋙ cm(l)
    let F := fun z => (J.obj z).fiber.obj.of.obj
    ∃ E : ∀ z, (F z).curve ≅ (F z).curve,
      (∀ z, (E z).hom.hom ≫ (F z).map = (F z).map ≫
        ((TargetPresheafAction.ofModObj T Y.over).act (D.obj z).base (g z)⁻¹).hom) ∧
      (∀ z, (E (w.obj z)).hom.hom = 𝟙 _) ∧
      (∀ {z u} (f : z ⟶ u), (E z).hom.hom ≫
            markedMapTotalCurveMap (degreeStableMapProperty Y n β) (J.map f) =
          markedMapTotalCurveMap (degreeStableMapProperty Y n β) (J.map f) ≫ (E u).hom.hom) ∧
      ∀ z, BigJFixedLoopWitness N (F z).curve (E z).hom.hom (v _ (g z)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α l hl hG hS N v hv W Q _ _ w D g hg hw J F
  obtain ⟨E,he,hu,hn,ht⟩ := bigJFixed_loop_labelled Y T hT n β α l hl
  refine ⟨fun z => E (D.obj z) (g z),fun z => he _ _,fun z => ?_,fun {z u} f => ?_,fun z => ?_⟩
  · dsimp only
    rw [hw]
    exact hu _
  · have h := hn (D.map f) (g u)
    rw [hg] at h
    exact h
  · obtain ⟨t,hb,hm,he'⟩ := ht (D.obj z) (g z)
    refine ⟨_,_,t,?_,hb,hm,he',hv _ _ _⟩
    erw [bigJFixed_loop_label_iso]
    rfl
end HodgeAtoms.Stack
