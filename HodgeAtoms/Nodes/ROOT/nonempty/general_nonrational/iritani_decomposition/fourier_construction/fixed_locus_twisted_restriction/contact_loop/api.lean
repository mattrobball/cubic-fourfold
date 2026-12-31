module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nilpotent_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_forgetting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forgetting_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack

import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import all TauCeti.CategoryTheory.Grothendieck.SingleObj

import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "U" => Over.mk (𝟙 S)

set_option backward.isDefEq.respectTransparency false in
/-- Infinite contact with a fixed subscheme bounds the character of the
marked cotangent representation on every label loop at this object. -/
theorem bigJFixed_contact_loop (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (D : Y.over.left.IdealSheafData)
    (hd : Over.homMk D.subschemeι rfl ∈
      (fixedPointFunctor (T).X Y.over).obj (op (Over.mk (D.subschemeι ≫ Y.over.hom))))
    (F : FppfSliceStack S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∀ (a : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ B.action)
      (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
    IsPrestableMarkedCotangentRepresentation i hG hS N →
    ∀ x : F.val.obj ⟨op U⟩,
    let v := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let ξ : MarkedMapObject Y.over.hom (𝟙 S) n := ((a.app ⟨v⟩).toFunctor.obj x).obj
    ((D.comap (ξ.of.obj.map ≫ pullback.fst Y.over.hom (𝟙 S))).stalkIdeal
      (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ)) = ⊥) →
    ∃ m : ℕ, m ≠ 0 ∧ ∀ g : U ⟶ (T).X, ∃ r : ℂ, r ^ m = 1 ∧
      ∀ s, N.carrier.val.map (bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c)).op s =
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom r) • s := by
  intro B c a hG hS N hN x v ξ hi
  let := degreeStableMapProperty_isClosed Y n β
  unfold c
  rw [bigJFixed_forgetting_witness]
  let y := (a.app ⟨v⟩).toFunctor.obj x
  have hs : ξ.of.obj.IsStableMap := stableMapObjectProperty_prop_iff.mp
    (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) («T» := ⟨op U⟩) (ξ := ξ) y.property)
  let c := stableMapLabelledCurveForgettingWitness Y T hT n β
  let w : MarkedCurveSections.Family n S := (c.app ⟨v⟩).toFunctor.obj y
  obtain ⟨e,he⟩ := bigJFixed_label_forgetting Y T hT n β U y
  obtain ⟨m,hm,bound⟩ := stableMap_infiniteContact_fixed_stabilizer_cotangent_pow_eq_one
    T Y.over D hd (𝟙 S) n ξ hs i (fun _ => hi.le.trans bot_le) hG hS N hN w e
  refine ⟨m,hm,?_⟩
  intro g
  let b : v ⟶ v := ⟨𝟙 _,(g : U ⟶ (T).X)⟩
  let d : y ⟶ (B.action.map b.toLoc).toFunctor.obj y :=
    (a.app ⟨v⟩).toFunctor.map ((F.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (a.naturality b.toLoc).hom.toNatTrans.app x
  obtain ⟨φ,hφ,hj⟩ := bigJFixed_label_symmetry (TargetPresheafAction.ofModObj T Y.over)
    U (g : U ⟶ (T).X) ξ d.hom
  let W : (markedCurveStack n).CoGrothendieck := ⟨S,w⟩
  let t : W ⟶ W := ⟨𝟙 _,(c.app ⟨v⟩).toFunctor.map d ≫
    (c.naturality b.toLoc).hom.toNatTrans.app y⟩
  have ht : bigJFixed_label_loop U x g (Y := markedCurveStack n) (a ≫ c) = t := by
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_heq _ t (bigJFixed_label_base U x g (a ≫ c))
      (bigJFixed_label_composite T F
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩ B a c U x g)
  rw [ht]
  apply bound (g⁻¹ : U ⟶ (T).X) t rfl
  have hc := congrArg (fun u => u ≫ yoneda.map ξ.of.obj.map) (he g d)
  dsimp only at hc
  rw [← yoneda.map_comp,← hj,hφ] at hc
  simp only [Category.assoc] at hc
  exact hc
end HodgeAtoms
