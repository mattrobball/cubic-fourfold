module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- A stable-map stack with no family over `Spec ℂ` itself has no points over any field. -/
@[blueprint "stable_map_no_points_of_no_complex_family"]
theorem stableMap_points_empty_of_no_complex_family
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (h : IsEmpty ((degreeStableMapProperty Y n β).prop
      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).FullSubcategory) :
    IsEmpty (StackPoints (stableMapDMRealization Y n β).X) := by
  refine ⟨fun p => ?_⟩
  have hprops := Stack.stableMapDMRealization_properties.{0} Y n β
  obtain ⟨hFibre, _, hFT, -, -, -⟩ := hprops
  let X := stableMapDMRealization Y n β
  obtain ⟨A, -, hLft⟩ := hFT.2
  have hSurj := Stack.smoothAtlas_pointOfScheme_surjective X.X A
  obtain ⟨s0, -⟩ := hSurj p
  haveI : LocallyOfFiniteType
      (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hLft
  have hJac : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace
    (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
  obtain ⟨c, -, hcClosed⟩ := nonempty_inter_closedPoints
    (X := A.U) (Z := Set.univ) ⟨s0, trivial⟩ isClosed_univ.isLocallyClosed
  have hc : IsClosed ({c} : Set A.U) := mem_closedPoints_iff.mp hcClosed
  let k := pointOfClosedPoint
    (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) c hc
  let x := (A.map.app (.mk (op (Spec (CommRingCat.of ℂ))))).toFunctor.obj
    (show ULift.{1} (Discrete ((Spec (CommRingCat.of ℂ)) ⟶ A.U)) from ⟨⟨k⟩⟩)
  have hstr_iso : ∀ {S : Scheme.{0}}
      {x y : X.X.toSchPseudofunctor.obj (.mk (op S))}, (x ≅ y) → X.str x = X.str y :=
    fun {S} _ _ e =>
      hom_eq (yoneda.obj (Spec (CommRingCat.of ℂ)))
        ((X.toBase.app (.mk (op S))).toFunctor.map e.hom)
  have hstr_nat : ∀ {U S : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) X.X)
      (v : S ⟶ U),
      X.str ((p.app (.mk (op S))).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩)) =
      v ≫ X.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
    intro U S p v
    have e1 : (p.app (.mk (op S))).toFunctor.obj
          (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) ≅
        (X.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
      ((p.app (.mk (op S))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : S ⟶ U =>
          (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩)) (Category.comp_id v).symm))) ≪≫
        (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app
          (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    refine (hstr_iso e1).trans ?_
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of ℂ)))
      ((X.toBase.naturality v.op.toLoc).hom.toNatTrans.app
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
  have hstr : X.str x = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [hstr_nat A.map k]
    exact pointOfClosedPoint_comp _ _ _
  obtain ⟨v, -⟩ := ((hFibre (Spec (CommRingCat.of ℂ)) (𝟙 (Spec (CommRingCat.of ℂ)))).2 x).mp hstr
  exact h.false v

end HodgeAtoms
