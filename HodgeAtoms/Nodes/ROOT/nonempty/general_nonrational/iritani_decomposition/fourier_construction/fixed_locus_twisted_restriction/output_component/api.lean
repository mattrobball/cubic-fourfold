module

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
/-- A nonzero localized cycle with nilpotent marked cap forces the
integral source component through the marking into the fixed locus. -/
theorem bigJFixed_output_component (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S)
      (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
      [ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)],
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    let G : AffineEquivariantDMStack ℂ 1 := ⟨F,A,hF⟩
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    ∀ z : LocalizedEquivariantChow G, z ≠ 0 →
    IsNilpotent (localizedEquivariantChernCap G
      (stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L) 1) →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    ∃ a : A.action ⟶ B.action, HEq a α ∧
    ∀ x : F.val.obj ⟨op U⟩,
    let v := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let ξ : MarkedMapObject Y.over.hom (𝟙 S) n := ((a.app ⟨v⟩).toFunctor.obj x).obj
    ∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
      (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
      (_ : ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
      (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∈ (fixedPointFunctor (T).X Y.over).obj (op Q') := by
  intro X F hF inst A G α P Q q L hL z hz hn
  letI := degreeStableMapProperty_isClosed Y n β
  let B := degreeStableMapCoherentAction Y T hT n β
  obtain ⟨a,hG,hS,N,ha,hN,hloop⟩ :=
    bigJFixed_nilpotent_action Y hT n β i F hF α L hL z hz hn
  refine ⟨a,ha,?_⟩
  intro x v ξ
  let y := (a.app ⟨v⟩).toFunctor.obj x
  have hs : ξ.of.obj.IsStableMap := stableMapObjectProperty_prop_iff.mp
    (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) («T» := ⟨op U⟩) (ξ := ξ) y.property)
  let c := stableMapLabelledCurveForgettingWitness Y T hT n β
  let w : MarkedCurveSections.Family n S := (c.app ⟨v⟩).toFunctor.obj y
  obtain ⟨e,he⟩ := bigJFixed_label_forgetting Y T hT n β U y
  apply bigJFixed_output_fixed Y.over ξ hs i hG hS N hN w e
  intro g _
  let b : v ⟶ v := ⟨𝟙 _,(g⁻¹ : U ⟶ (T).X)⟩
  let d : y ⟶ (B.action.map b.toLoc).toFunctor.obj y :=
    (a.app ⟨v⟩).toFunctor.map ((F.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (a.naturality b.toLoc).hom.toNatTrans.app x
  obtain ⟨φ,hφ,hj⟩ := bigJFixed_label_symmetry (TargetPresheafAction.ofModObj T Y.over)
    U (g⁻¹ : U ⟶ (T).X) ξ d.hom
  let W : (markedCurveStack n).CoGrothendieck := ⟨S,w⟩
  let t : W ⟶ W := ⟨𝟙 _,(c.app ⟨v⟩).toFunctor.map d ≫
    (c.naturality b.toLoc).hom.toNatTrans.app y⟩
  have ht : bigJFixed_label_loop U x g⁻¹ (Y := markedCurveStack n) (a ≫ c) = t := by
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_heq _ t (bigJFixed_label_base U x g⁻¹ (a ≫ c))
      (bigJFixed_label_composite T F
        ⟨(degreeStableMapProperty Y n β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩ B a c U x g⁻¹)
  refine ⟨φ,t,?_,rfl,?_,?_⟩
  · rw [inv_inv] at hφ
    exact hφ
  · rw [← ht]
    have h := hloop U x g⁻¹
    rw [bigJFixed_forgetting_witness] at h
    exact h
  · rw [hj]
    exact (he g⁻¹ d).symm
end HodgeAtoms
