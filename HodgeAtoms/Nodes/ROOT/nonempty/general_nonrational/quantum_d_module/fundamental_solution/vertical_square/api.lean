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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_realization.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data_class
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import all HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.ordinary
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

open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false


open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
attribute [local instance] smallEtaleHasDerivedCategory
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Reindex a pushforward equality against a family of classes. -/
theorem verticalPieceReindex {N L : StackOver SC} (hn : IsSeparatedDMFiniteType N)
    (hp : IsSeparatedDMFiniteType L) (g : StackOver.Hom N L)
    (hg : IsProperMorphismDMStacks hn hp g) (v : ∀ j, rationalChowGroup L.X j)
    {i j : ℤ} (e : i = j) (x : rationalChowGroup N.X i) (y : rationalChowGroup N.X j)
    (h : rationalChowReindex e x = y) (hi : chowProperPushforward ℂ i hn hp g hg x = v i) :
    chowProperPushforward ℂ j hn hp g hg y = v j := by
  subst j
  rw [rationalChowReindex_rfl] at h
  exact h ▸ hi

/-- Compare the virtual classes for a target which is a product étale locally by passing through the two relative obstruction theories on the same curve. -/
theorem verticalSquareClassOfProduct
    {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] (s d : ℕ)
    (Yb : Over B) [IsIntegral Yb.left] [IsProjective (Yb.hom ≫ b₀)]
    [SmoothOfRelativeDimension d (Yb.hom ≫ b₀)]
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b₀⟩ (s : ℤ))
    {W Z : Scheme.{0}} (fw : W ⟶ SC) (l : Z ⟶ B) [Etale l] [Surjective l]
    (z : pullback fw (l ≫ b₀) ≅ pullback Yb.hom l)
    (hz : z.hom ≫ pullback.snd Yb.hom l = pullback.snd _ _)
    (N : StackOver SC) (bm : StackInGroupoids.Hom N.X (schemeStack B))
    (wb : bm.vcomp (schemeStackMap b₀) = N.toBase) :
      let V : SmoothProjectiveComplexVariety :=
        { scheme := Yb.left
          structureMap := Yb.hom ≫ b₀
          smooth := SmoothOfRelativeDimension.smooth d _ }
      ∀ (n : ℕ) (_m : Fin n) (β : IntegralSingularHomology 2 (ComplexPoint V.over)),
        let M := stableMapDMRealization V n β
        let D := degreeStableMapProperty V n β
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n β
        let Q := stableMapObjectProperty V.structureMap n
        ∀ (hM : IsSeparatedDMFiniteType M),
      ∀ (hn : IsSeparatedDMFiniteType N)
        (base : StackOver (Spec (CommRingCat.of ℂ)))
        (sm : SmoothAlgebraicStackOfDimension base (s : ℤ))
        (f : StackOver.Hom N base)
        (E : RelativePerfectObstructionTheory f.left hn.1 sm.1)
        (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hn sm f E r₁ r₀)
        (_ : Smooth Yb.hom)
        (Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Yb.hom n)) ≅ bm))
        (pcur : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} pcur ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Yb.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
      (s : ℤ) + r₀ - r₁ = gwVirtualDimension V n β →
      IsStableMapSquareObstructionArrow Yb n ((n : ℤ) - 3 + s)
        (StackOver.mk N.X bm) Φ pcur mp hBG hBS hCG hCS hn.1 sm.1 f.left E →
          let α := (verticalStableMapComparison Yb.hom b₀ n _m).choose
          ∀ (L : ClosedSubstack M.X) (g : StackOver.Hom N (L.toStackOver M)),
            g.left.IsFiberwiseEquiv →
            Nonempty (((show N.X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
              g.left.vcomp (L.inclusionOver M).left) ≫ sliceExtensionMap D.ι) ≅
              (Φ ≫ α) ≫ sliceExtensionMap Q.ι) →
          ∀ (hp : IsSeparatedDMFiniteType (L.toStackOver M))
            (hi : IsProperMorphismDMStacks hp hM (L.inclusionOver M))
            (ho : representableOpenImmersion M.X.toSchPseudofunctor
              (L.toStackOver M).X.toSchPseudofunctor (L.inclusionOver M).left),
            ∃ hg : IsProperMorphismDMStacks hn hp g,
              let d := (s : ℤ) + r₀ - r₁
              chowProperPushforward ℂ d hn hp g hg (behrendFantechiVirtualClass hn sm f E H) =
                openChowRestriction hp hM (L.inclusionOver M) ho d (virtualFundamentalClass V n β d) := by
  intro V n m β M D Q hM hn base sm f E r₁ r₀ H hY Φ hb pc mp bg bs cg cs hv hs α L g hg hc hp hi ho
  let BB := StackOver.ofSlice (prestableCurveStack n B) bg bs
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) cg cs
  let pp : StackInGroupoids.Hom N.X BB.X := Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap pc)
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let U := twoFibreProductStack pp qq
  let r : StackInGroupoids.Hom U N.X := TauCeti.Stack.twoFiberProduct.fst pp qq
  unfold IsStableMapSquareObstructionArrow at hs
  refine hs.elim fun D₂ h => h.elim fun hb₂ h => h.elim fun hf h => h.elim fun P h =>
    h.elim fun tr h => h.elim fun A h => h.elim fun ji h => h.elim fun i h =>
    h.elim fun hι h => h.elim fun he h => h.elim fun tr₁ hmor => ?_
  have o := verticalOrdinaryData b₀ s d Yb N bm wb n m β hM hn hY Φ hb
    pc mp bg bs cg cs D₂ hb₂ hf L g hg hc hp hi ho
  refine o.elim fun D' h => h.elim fun hD h => h.elim fun q h => h.elim fun π h =>
    h.elim fun hπ h => h.elim fun e h => h.elim fun C₁ h => h.elim fun q₁ h =>
    h.elim fun ρ₁ h => h.elim fun ec₁ h => h.elim fun is₁ h => h.elim fun D₁ h =>
    h.elim fun hF h => h.elim fun ev h => h.elim fun j h => h.elim fun dc h =>
    h.elim fun βc h => h.elim fun δ h => h.elim fun coh h => h.elim fun t₁ h =>
    h.elim fun t₀ h => h.elim fun J h => h.elim fun hgp hj => ?_
  have ht := verticalMixedTrace Yb n s hn bm Φ pc mp bg bs cg cs D₂
  have nod := twoFibreProductFst_nodal_inputs_of_slice Yb n hn Φ pc mp bg bs cg cs
  let C := StackOver.mk BB.X (D₂.b.vcomp (schemeStackMap b₀))
  let S' := StackOver.mk (schemeStack B) (schemeStackMap b₀)
  let p : StackOver.Hom N S' := Over.homMk bm wb
  let G : StackOver.Hom N C := Over.homMk pp (by
    change pp.vcomp (D₂.b.vcomp (schemeStackMap b₀)) = N.toBase
    rw [← strongTrans_vcomp_assoc, ← hf, wb])
  let h : StackOver.Hom C S' := Over.homMk D₂.b rfl
  have hC := verticalMixedGeometry b₀ BB.X D₂.b _ D₂.hB_dim
  have htr := ht.2 D₁.tr D₁.valid.2.2.2.1 D₁.system
  have v := verticalDataClass b₀ (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford SC)
    hn hB sm hC p f G h D₂.hB_dim.2.1 i hι he E H P tr₁ hf hD rfl q π hπ e
    Yb.hom fw l z hz r ec₁ (twoFibreProductComm pp qq) D₁ D₂ hF ev j dc βc δ coh
    nod.1 (isSeparatedDMFiniteType_compactSpace hn) nod.2.1 (isSeparatedDMFiniteType_hasQcqsDiagonal hn)
    nod.2.2.1 nod.2.2.2 ht.1 htr tr A J ji hmor (hj.1.trans hv.symm)
  refine ⟨hgp,?_⟩
  exact verticalPieceReindex hn hp g hgp (fun j => openChowRestriction hp hM _ ho j
    (virtualFundamentalClass V n β j)) (hj.1.trans hv.symm) _ _ v hj.2
end HodgeAtoms
