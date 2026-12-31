module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.def.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_relabel
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.rescaling

import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.total.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.base
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.lift
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.comp
public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] stableMapObjectProperty_isClosed
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- Identity components of the naturality cells allow comparison across an equality of actions. -/
theorem mixedSwap_restriction_id {B : Scheme.{0}}
    {F G : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (h : F = G) (t : F ⟶ F) (u : G ⟶ G)
    (ha : ∀ i, HEq (t.app i) (u.app i))
    (ht : ∀ {i j} (f : i ⟶ j) (x : F.obj i), HEq ((t.naturality f).hom.toNatTrans.app x)
      (𝟙 ((t.app j).toFunctor.obj ((F.map f).toFunctor.obj x))))
    (hu : ∀ {i j} (f : i ⟶ j) (x : G.obj i), HEq ((u.naturality f).hom.toNatTrans.app x)
      (𝟙 ((u.app j).toFunctor.obj ((G.map f).toFunctor.obj x)))) :
    Eq.mp (congrArg (fun C : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) h) t = u := by
  subst G
  refine mixedSwap_restriction rfl t u ha ?_
  intro i j f x y hxy
  have : x = y := eq_of_heq hxy
  subst y
  refine (ht f x).trans (HEq.trans ?_ (hu f x).symm)
  rw [eq_of_heq (ha j)]

/-- The underlying slice map of the restricted coherent permutation is forward reindexing. -/
theorem mixedSwap_degree
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ) :
    ∀ (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (hT : IsSplitTorusOver T)
      (σ : Equiv.Perm (Fin n)),
          letI := degreeStableMapProperty_isClosed Y n β
          let A := degreeStableMapCoherentAction Y T hT n β
          ∀ (t : A.action ⟶ A.action),
      (∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom) →
      (∀ {i j} (f : i ⟶ j) (x : A.action.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
            (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨j.as.base⟩).toCatHom.toFunctor.obj
            ((A.action.map f).toFunctor.obj x)))) →
      let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
      let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
      let t' := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T)) (A := A) (A' := A) t
      Eq.mp (congrArg (fun C : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0,1} =>
        C ⟶ C) X.action.restrict) (J.whiskerLeft t') =
        markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
          (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) := by
  intro β hT σ
  letI := degreeStableMapProperty_isClosed Y n β
  intro A t ht hn X J t'
  let RX' := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
    (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
  refine mixedSwap_restriction_id X.action.restrict (J.whiskerLeft t') RX' ?_ ?_ ?_
  · intro i
    unfold t' RX'
    rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
    apply heq_of_eq
    apply Cat.Hom.ext
    rw [markedMapReindexSlice_app]
    exact congrArg Cat.Hom.toFunctor (ht _)
  · intro i j f x
    unfold t'
    rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
    let C := (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map (𝟙 T))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor
    refine (hn (C.map (J.map f)) x).trans ?_
    have E := ht (C.obj (J.obj j))
    change HEq _ (𝟙 ((t.app (C.obj (J.obj j))).toFunctor.obj ((A.action.map (C.map (J.map f))).toFunctor.obj x)))
    rw [E]
  · intro i j f x
    exact (markedMapReindexSlice_nat_heq Y.structureMap n (degreeStableMapProperty Y n β)
      σ (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) f x).2


end HodgeAtoms
