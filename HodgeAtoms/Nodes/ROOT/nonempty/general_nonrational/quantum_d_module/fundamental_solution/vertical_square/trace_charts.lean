module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.nodal_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.torsor
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_square.trace_fibre
import StacksFrontier.AlgebraicGeometry.GradedProperCohomology.CohomologyDirectSum
import TauCeti.Topology.Maps.Proper.Basic

public section

open Opposite HodgeAtoms.Stack
open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "SC" => Spec (CommRingCat.of ℂ)

/-- The universal curve of a family of genus-zero stable maps with nodal charts is representable over the
base of the family, and every normalized trace of it is invertible. -/
theorem verticalMixedTrace_of_charts {B : Scheme.{0}} (Yb : Over B) [Smooth Yb.hom] (n : ℕ)
    {N : StackOver SC} (hn : IsSeparatedDMFiniteType N)
        (Φ : N.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Yb.hom n))
        (pcur : stableMapSlicePseudofunctor Yb.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} pcur ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Yb.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)) :
      let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
      let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
      let pp : StackInGroupoids.Hom N.X BB.X := Φ ≫ sliceExtensionMap pcur
      let qq : StackInGroupoids.Hom CC.X BB.X :=
        sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
      let U := twoFibreProductStack pp qq
      let r : StackInGroupoids.Hom U N.X := TauCeti.Stack.twoFiberProduct.fst pp qq
      ∀ (hU : IsDeligneMumford U) (hc : hasAffineNodalSchemeCharts r),
        IsRepresentableWith (fun _ _ _ => True) r ∧
        ∀ (tr : SchemeNodalTraceFamily.{0}), IsNormalizedSchemeTraceFamily tr →
          ∀ system : NodalTraceDescentSystem tr,
            IsIso (system.descent r hU hn.1 hc).data.trace := by
  intro BB CC pp qq U r hU hc
  refine ⟨?_, fun tr htr system => ?_⟩
  · exact (nodalSchemeCharts_proper_flat_fp r hU hn.1 hc).2.representable
  · have htrace := nodalTrace_isIso_genusZero
      (C := StackOver.mk U (r.vcomp N.toBase)) (M := N) (Over.homMk r rfl)
      hU hn.1 hc (by
        intro k _ _ s
        obtain ⟨R, C, f, hfpre, hfgen, e, he⟩ :=
          Stack.verticalMixedFibre_genusZero Yb n Φ pcur mp hBG hBS hCG hCS k s
        haveI : PrestableFamily f := hfpre
        haveI : IsProper f := hfpre.toIsProper
        refine ⟨R, C, f, e, he, inferInstance, ?_, ?_⟩
        · exact (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily f).1.le
        · haveI : CompactSpace C :=
            IsProperMap.compactSpace (AlgebraicGeometry.Scheme.Hom.isProperMap f)
          haveI : QuasiSeparatedSpace C :=
            Stacks.AlgebraicGeometry.GradedProperCohomology.quasiSeparatedSpace_of_isProper_over_affine f
          have hsub : Subsingleton (↥((Scheme.Modules.cohomologyFunctor C 1).obj
              (SheafOfModules.unit C.ringCatSheaf))) :=
            subsingleton_cohomology_one_of_genusZero f hfgen
          haveI := hsub
          exact AddCommGrpCat.isZero_of_subsingleton _) tr htr system
    exact htrace

end HodgeAtoms
