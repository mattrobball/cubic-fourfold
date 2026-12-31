module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_coverage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_factor_partition
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_factor_over
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_disjoint
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.fibre_values.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map
public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] degreeStableMapProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The `i`-th component of the joint evaluation of a degree-`β` family over a
test scheme is the evaluation at marking `i` of any marked-map family
isomorphic to its image under the inclusion of the degree property. -/
theorem verticalEvaluationAtMark (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
    let D := degreeStableMapProperty V n β
    letI _hd := degreeStableMapProperty_isClosed V n β
    ∀ (U : Scheme.{0}) (x : (sliceExtension D.fullsubcategory).obj ⟨op U⟩)
      (z : (sliceExtension (markedMapSlicePseudofunctor V.structureMap n)).obj ⟨op U⟩),
      Nonempty (((sliceExtensionMap D.ι).app ⟨op U⟩).toFunctor.obj x ≅ z) →
      ∀ i : Fin n,
      (((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj x).down.as ≫
        WidePullback.π (fun _ : Fin n => V.structureMap) i =
      eqToHom z.property.symm ≫ z.val.fiber.of.obj.curve.marking i ≫
        z.val.fiber.of.obj.map ≫ pullback.fst V.structureMap z.val.base.hom := by
  intro D U x z hne i
  obtain ⟨e⟩ := hne
  obtain ⟨⟨⟨U₀, _, b⟩, ξ⟩, hB⟩ := x
  change U₀ = U at hB
  subst hB
  -- Step 1: the joint evaluation at the destructured family, via `onFamily`.
  have hon := evaluationProductMorphism_onFamily V n β _ b ξ
  have hpt : (((evaluationProductMorphism V n β).left.app ⟨op _⟩).toFunctor.obj
        ((inclFibre _ b).obj ξ)).down.as =
      pt (yoneda.obj (schemePower V.over n).left)
        (((evaluationProductMorphism V n β).left.app ⟨op _⟩).toFunctor.obj
          ((inclFibre _ b).obj ξ)) := rfl
  have hπ : (schemePowerLift V.over n
        (fun j => degreeEvaluationOver V n β (Over.mk b) j ξ)).left ≫
        WidePullback.π (fun _ : Fin n => V.structureMap) i =
      (degreeEvaluationOver V n β (Over.mk b) i ξ).left :=
    WidePullback.lift_π _ _ _ _ i
  have hdeg : degreeEvaluationOver V n β (Over.mk b) i ξ =
      markedMapMark n i ξ.obj :=
    degreeEvaluationOver_eq_markedMapMark V n β (Over.mk b) i ξ
  have step1 : (((evaluationProductMorphism V n β).left.app ⟨op _⟩).toFunctor.obj
        ((inclFibre _ b).obj ξ)).down.as ≫
        WidePullback.π (fun _ : Fin n => V.structureMap) i =
      ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫
        pullback.fst V.structureMap b := by
    rw [hpt, hon, hπ, hdeg, markedMapMark_left]
  -- Step 2: transport the marking evaluation over the fibre isomorphism.
  -- The forgotten family, on the destructured family, is `⟨Over.mk b, ξ.obj⟩`.
  have hwval : (((sliceExtensionMap D.ι).app ⟨op _⟩).toFunctor.obj
        ((inclFibre _ b).obj ξ)).val =
      (⟨Over.mk b, ξ.obj⟩ :
        (markedMapSlicePseudofunctor V.structureMap n).CoGrothendieck) := by
    have h := Functor.congr_obj (sliceMap_inclFibre_eq D.ι _ b) ξ
    exact congrArg Subtype.val h
  let φ1 : (⟨Over.mk b, ξ.obj⟩ :
        (markedMapSlicePseudofunctor V.structureMap n).CoGrothendieck) ⟶ z.val :=
    Eq.mp (congrArg (· ⟶ z.val) hwval) e.hom.1
  have hφ1def : φ1 = Eq.mp (congrArg (· ⟶ z.val) hwval) e.hom.1 := rfl
  have cast_base : ∀ {a a' : (markedMapSlicePseudofunctor V.structureMap n).CoGrothendieck}
      (h : a = a') (f : a ⟶ z.val),
      (Eq.mp (congrArg (· ⟶ z.val) h) f).base =
        eqToHom (congrArg (fun x : (markedMapSlicePseudofunctor V.structureMap n).CoGrothendieck => x.base) h).symm ≫ f.base := by
    intro a a' h f
    cases h
    exact (Category.id_comp f.base).symm
  have eqToHom_left' : ∀ {X Y : Over (Spec (CommRingCat.of ℂ))} (p : X = Y),
      (eqToHom p).left = eqToHom (congrArg Over.left p) := by
    intro X Y p
    cases p
    rfl
  have huniq : ∀ {X Y : Scheme.{0}} (p q : X = Y), eqToHom p = eqToHom q := by
    intro X Y p q
    cases p
    cases q
    rfl
  have heval : ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫
        pullback.fst V.structureMap b =
      φ1.base.left ≫ (z.val.fiber.of.obj.curve.marking i ≫
        z.val.fiber.of.obj.map ≫ pullback.fst V.structureMap z.val.base.hom) := by
    have h1 : markedMapMark n i ξ.obj =
        markedMapMark n i ((markedMapPull V.structureMap n φ1.base).obj
          z.val.fiber) :=
      markedMapMark_eq_of_hom n i φ1.fiber
    have h2 : markedMapMark n i ((markedMapPull V.structureMap n φ1.base).obj
          z.val.fiber) =
        φ1.base ≫ markedMapMark n i z.val.fiber :=
      markedMapMark_pull n i φ1.base z.val.fiber
    have h3 := congrArg (fun f : Over.mk b ⟶ V.over => f.left) (h1.trans h2)
    simp only [markedMapMark_left, Over.comp_left] at h3
    exact h3
  have hfac : 𝟙 _ =
      eqToHom (((sliceExtensionMap (degreeStableMapProperty V n β).ι).app
          ⟨op _⟩).toFunctor.obj ((inclFibre _ b).obj ξ)).property.symm ≫
        e.hom.1.base.left ≫ eqToHom z.property :=
    @CategoryTheory.IsHomLift.fac _ _ _ _ (totalProj
        (markedMapSlicePseudofunctor V.structureMap n)) _ _ _ _
      (𝟙 _) e.hom.1 e.hom.2
  have hbase : eqToHom (((sliceExtensionMap (degreeStableMapProperty V n β).ι).app
        ⟨op _⟩).toFunctor.obj ((inclFibre _ b).obj ξ)).property.symm ≫
        e.hom.1.base.left =
      eqToHom z.property.symm := by
    calc eqToHom (((sliceExtensionMap (degreeStableMapProperty V n β).ι).app
            ⟨op _⟩).toFunctor.obj ((inclFibre _ b).obj ξ)).property.symm ≫
          e.hom.1.base.left =
        (eqToHom (((sliceExtensionMap (degreeStableMapProperty V n β).ι).app
            ⟨op _⟩).toFunctor.obj ((inclFibre _ b).obj ξ)).property.symm ≫
          e.hom.1.base.left ≫ eqToHom z.property) ≫
          eqToHom z.property.symm := by simp
      _ = 𝟙 _ ≫ eqToHom z.property.symm := by simp only [← hfac, Functor.id_obj]
      _ = eqToHom z.property.symm := Category.id_comp _
  have hφ1base : φ1.base.left = eqToHom z.property.symm := by
    rw [hφ1def, cast_base hwval e.hom.1, Over.comp_left, eqToHom_left']
    exact (congrArg (· ≫ e.hom.1.base.left) (huniq _ _)).trans hbase
  have step2 : ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫
        pullback.fst V.structureMap b =
      eqToHom z.property.symm ≫ z.val.fiber.of.obj.curve.marking i ≫
        z.val.fiber.of.obj.map ≫ pullback.fst V.structureMap z.val.base.hom := by
    calc ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫
          pullback.fst V.structureMap b =
        φ1.base.left ≫ (z.val.fiber.of.obj.curve.marking i ≫
          z.val.fiber.of.obj.map ≫
          pullback.fst V.structureMap z.val.base.hom) := heval
      _ = eqToHom z.property.symm ≫ (z.val.fiber.of.obj.curve.marking i ≫
            z.val.fiber.of.obj.map ≫
            pullback.fst V.structureMap z.val.base.hom) := by rw [hφ1base]
  exact step1.trans step2

end HodgeAtoms
