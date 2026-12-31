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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_clopen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_fold.api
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

theorem verticalPieceCap
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0)
    (_hspec : a₀ = mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)) :
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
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
        (b : IntegralSingularHomology 2 (ComplexPoint W.over))
        {C : Type} (A : FiniteBorelDescendantStage C n s (2*s)
          (borelApproximation (ComplexPoint W.over) s) (borelApproximation PUnit s))
        (x : C), IsGeometricStableMapBorelStage W n b s (A.reindex (fun _ : PUnit.{1} => x)) →
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let F := stableMapEquivariantChowStack W T hT n b (𝟙 T)
        let q₀ := stackActionQuotientForget T F.stack F.action
        let N := a₀.mixed q₀
        let bm := (StackOver.twoFibreProductSnd q₀ a₀.classifying).left
        let M := stableMapDMRealization V n β
        let D := degreeStableMapProperty V n β
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
        let Q := stableMapObjectProperty V.structureMap n
        A.v x + s = gwVirtualDimension V n β →
        ∀ (hM : IsSeparatedDMFiniteType M),
        A.M x = N ∧ IsSeparatedDMFiniteType N ∧
        ∃ Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n),
          Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm) ∧
          IsNaturalMixedStableMap W T hT (𝟙 T) n b a₀ Yb cover Φ ∧
          let α := (verticalStableMapComparison Yb.hom p₀.quotient.hom n _m).choose
          ∀ (L : ClosedSubstack M.X) (g : StackOver.Hom N (L.toStackOver M)),
            g.left.IsFiberwiseEquiv →
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              g.left.vcomp (L.inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
              (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
          ∀ (hp : IsSeparatedDMFiniteType (L.toStackOver M))
            (hi : IsProperMorphismDMStacks hp hM (L.inclusionOver M))
            (ho : representableOpenImmersion M.X.toSchPseudofunctor
              (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left),
            ∀ k : Fin n → ℕ,
            ∃ (q : StackOver.Hom (A.M x) M)
              (hq : IsProperMorphismDMStacks (A.hM x) hM q),
              HEq q.left (g.left.vcomp (L.inclusionOver M).left) ∧
              ∀ (t : ℕ) (_ : descendantCycleDim V n k β = (t : ℤ))
                (hx' : (stageCappedCycle A x k).1 = (t : ℤ)),
                chowProperPushforward ℂ (t : ℤ) (A.hM x) hM q hq (hx' ▸ (stageCappedCycle A x k).2) =
                chowProperPushforward ℂ (t : ℤ) hp hM (L.inclusionOver M) hi
                  (openChowRestriction hp hM (L.inclusionOver M) ho (t : ℤ)
                    (descendantPsiCapClass V n β k (t : ℤ))) := by
  refine fun Yb cover ha _ _ _ n m β b C A x hx hv hM => ?_
  have v := verticalPieceVirtual W s _hs a₀ _hspec Yb cover ha n m β b A x hx hv hM
  have h := v.2.2.choose_spec
  refine ⟨v.1,v.2.1,v.2.2.choose,h.1,h.2.1,?_⟩
  refine fun L g hg hc hp hi ho k => ?_
  have a := h.2.2 L g hg hc hp hi ho
  have z := a.choose_spec.choose_spec
  refine ⟨a.choose,a.choose_spec.choose,z.1,?_⟩
  have ψ := verticalPiecePsi W s _hs a₀ _hspec Yb cover ha n m β b A x hx hM v.1
    v.2.2.choose h.1 h.2.1 L g hg hc a.choose a.choose_spec.choose z.1
  refine fun t _ ht => verticalPieceFold A x _ β
    (fun j => (chowProperPushforward ℂ j (A.hM x) hM a.choose a.choose_spec.choose))
    (fun j y => chowProperPushforward ℂ j hp hM _ hi (openChowRestriction hp hM _ ho j y))
    z.2 ψ (verticalPieceClopen _ n β hM L hp hi ho) k t ht

end HodgeAtoms
