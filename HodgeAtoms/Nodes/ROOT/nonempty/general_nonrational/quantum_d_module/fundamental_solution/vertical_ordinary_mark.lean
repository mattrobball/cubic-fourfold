module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
public import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_homology_sum
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fiber_assembly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre_dimension
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_partition
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_evaluation_at_mark
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.fibre_values.api
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public section
open Opposite
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

theorem verticalOrdinaryMark (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over]
    (s : ℕ) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0) :
    let p₀ := a₀.pair
    ∀ (Yb : Over p₀.quotient.left),
      ∀ [IsIntegral Yb.left]
        [IsProjective (Yb.hom ≫ p₀.quotient.hom)]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          (Yb.hom ≫ p₀.quotient.hom)],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := Yb.left
          structureMap := (Yb.hom ≫ p₀.quotient.hom)
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      ∀ (n : ℕ) (_m : Fin n)
        (β : IntegralSingularHomology 2 (ComplexPoint V.over))
        (b : IntegralSingularHomology 2 (ComplexPoint W.over)),
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let F := stableMapEquivariantChowStack W T hT n b (𝟙 T)
        let q₀ := stackActionQuotientForget T F.stack F.action
        let N := a₀.mixed q₀
        let M := stableMapDMRealization V n β
        let D := degreeStableMapProperty V n β
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
        let Q := stableMapObjectProperty V.structureMap n
        ∀ (Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n)),
          let α := (verticalStableMapComparison Yb.hom p₀.quotient.hom n _m).choose
          ∀ (L : ClosedSubstack M.X) (g : StackOver.Hom N (L.toStackOver M)),
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              g.left.vcomp (L.inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
              (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
      ∀ (U : Scheme.{0}) (z : N.X.toSchPseudofunctor.obj ⟨op U⟩) (i : Fin n),
        let l := (Φ.app ⟨op U⟩).toFunctor.obj z
        let ζ := l.val.fiber.obj.of.obj
        (((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
          (((g.left.vcomp (L.inclusionOver M).left).app ⟨op U⟩).toFunctor.obj z)).down.as ≫ WidePullback.π (fun _ : Fin n => V.structureMap) i =
          eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst Yb.hom l.val.base.hom := by
  intro p₀ Yb inst1 inst2 inst3 V n m β b hT F q₀ N M D Q Φ α L g hcell U z i l ζ
  haveI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
  haveI : Q.IsClosedUnderMapObj := stableMapObjectProperty_isClosed V.structureMap n
  set zf := (((Φ ≫ α) ≫ sliceExtensionMap Q.ι).app ⟨op U⟩).toFunctor.obj z with hzf
  set αc := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose
  set r := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose_spec.2.choose with hrdef
  set e := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose_spec.2.choose_spec.2.choose with hedef
  have hr := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose_spec.2.choose_spec.1
  have hk := (verticalStableMapComparison Yb.hom p₀.quotient.hom n m).choose_spec.2.choose_spec.2.choose_spec.2.1
  have hmark := (hk ⟨U, l⟩).2.1 i
  have hmap := (hk ⟨U, l⟩).2.2
  have hbase := hr ⟨U, l⟩
  set w := (α.app ⟨op U⟩).toFunctor.obj l with hwdef
  have hzval : zf.val = (Pseudofunctor.CoGrothendieck.map Q.ι).obj w.val := by
    rw [hzf, hwdef]
    show (((sliceExtensionMap Q.ι).app ⟨op U⟩).toFunctor.obj
      ((α.app ⟨op U⟩).toFunctor.obj l)).val = _
    rw [sliceMap_app]
    exact sliceMapFib_obj_val Q.ι U _
  set zf2 : (sliceExtension (markedMapSlicePseudofunctor V.structureMap n)).obj ⟨op U⟩ :=
    ⟨(Pseudofunctor.CoGrothendieck.map Q.ι).obj w.val, w.property⟩ with hzf2
  have eiso : (((sliceExtensionMap D.ι).app ⟨op U⟩).toFunctor.obj
        (((g.left.vcomp (L.inclusionOver M).left).app ⟨op U⟩).toFunctor.obj z) ≅ zf) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcell.some ⟨op U⟩)).app z
  have hne2 : Nonempty (((sliceExtensionMap D.ι).app ⟨op U⟩).toFunctor.obj
        (((g.left.vcomp (L.inclusionOver M).left).app ⟨op U⟩).toFunctor.obj z) ≅ zf2) :=
    ⟨eiso.trans (eqToIso (Subtype.ext hzval))⟩
  have heval := verticalEvaluationAtMark V n β U _ zf2 hne2 i
  have stepA : ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫
        pullback.fst (Yb.hom ≫ p₀.quotient.hom) ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).base.hom =
      (r.hom.app ⟨U, l⟩).left ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫
        ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom := by
    calc ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫
          pullback.fst (Yb.hom ≫ p₀.quotient.hom) ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).base.hom
        = ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((e ⟨U, l⟩).hom ≫
            ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom) :=
        congrArg (fun f => ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ f) hmap
      _ = (((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ (e ⟨U, l⟩).hom) ≫
            ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom := by
          simp only [Category.assoc]
      _ = ((r.hom.app ⟨U, l⟩).left ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i) ≫
            ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom := by
          rw [hmark]
      _ = (r.hom.app ⟨U, l⟩).left ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫
            ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom := by
          simp only [Category.assoc]
  have stepB : eqToHom w.property.symm ≫ (r.hom.app ⟨U, l⟩).left =
      eqToHom l.property.symm := by
    have h3 : (r.hom.app ⟨U, l⟩).left ≫ eqToHom l.property = eqToHom w.property := hbase
    have hself : ∀ p : U = U, eqToHom p = 𝟙 U := fun p => by cases p; rfl
    have hp : eqToHom w.property.symm ≫ eqToHom w.property = 𝟙 U :=
      (eqToHom_trans w.property.symm w.property).trans (hself _)
    have h5 : eqToHom l.property.symm ≫ eqToHom l.property = 𝟙 U :=
      (eqToHom_trans l.property.symm l.property).trans (hself _)
    apply (CategoryTheory.cancel_mono (eqToHom l.property)).mp
    rw [Category.assoc, h3, hp, h5]
  rw [heval]
  show eqToHom w.property.symm ≫ ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫
      ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst (Yb.hom ≫ p₀.quotient.hom) ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).base.hom =
    eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫
      pullback.fst Yb.hom l.val.base.hom
  calc eqToHom w.property.symm ≫ ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫
        ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫ pullback.fst (Yb.hom ≫ p₀.quotient.hom) ((Pseudofunctor.CoGrothendieck.map αc ⋙ sliceExtensionTotalComparison (stableMapObjectProperty (Yb.hom ≫ p₀.quotient.hom) n).fullsubcategory).obj ⟨U, l⟩).base.hom
      = eqToHom w.property.symm ≫ ((r.hom.app ⟨U, l⟩).left ≫
          ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫
          pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom) :=
      congrArg (fun f => eqToHom w.property.symm ≫ f) stepA
    _ = (eqToHom w.property.symm ≫ (r.hom.app ⟨U, l⟩).left) ≫
          ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫
          pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom := by
        simp only [Category.assoc]
    _ = eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫
          pullback.fst Yb.hom l.val.base.hom :=
      (congrArg (· ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.curve.marking i ≫ ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).fiber.obj.of.obj.map ≫
        pullback.fst Yb.hom ((sliceExtensionTotalComparison (stableMapObjectProperty Yb.hom n).fullsubcategory).obj ⟨U, l⟩).base.hom) stepB).trans rfl

end HodgeAtoms
