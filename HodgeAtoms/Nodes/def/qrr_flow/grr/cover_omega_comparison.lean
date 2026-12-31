module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_lines
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source
import StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsRestriction
import StacksFrontier.Topology.Sheaves.Modules.DifferentialsOfSiteBridge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialsRepresentable

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding

/-! # The omega part of the dualizing bundle of the ambient curve of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

theorem qrrFlowGRRCover_omegaComparison {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) [LocallyOfFinitePresentation c.ambientProj.left]
    [PrestableFamily c.proj.left] :
    ∃ ω : c.ambientCurve.left.Modules, IsFiniteLocallyFreeOfRank.{0, 0, 0} ω 1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj ω ≅
        (Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj
          Ω(c.ambientProj.left)) ∧
      Nonempty ((Scheme.Modules.pullback c.incCurve.left).obj ω ≅
        schemeNodalDualizingLine (𝟙 c.base.left) c.proj.left c.proj.left (Category.comp_id _)) := by
  have hpre : PrestableFamily c.ambientProj.left := by
    by_cases hs : δ ≠ 0 ∨ 3 ≤ n + 1
    · exact qrrFlowGRRCover_ambientPrestable c hs
    · -- The unstable case: the stable-map stack to `A` is empty, so the ambient base is empty.
      push Not at hs
      obtain ⟨hδ, hn⟩ := hs
      subst hδ
      by_cases hne : Nonempty ↥c.ambientBase.left
      · exfalso
        obtain ⟨H, hH⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety A
        obtain ⟨N, j, hj, -⟩ :=
          HodgeAtoms.isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
        haveI : AlgebraicGeometry.IsClosedImmersion j.left := hj
        have hempty := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} A (n + 1) 0
          (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A (n + 1) 0)
          (HilbertGraph.homologicalDegreeComponent_isStack.{0} A (n + 1) 0) N j
          (by dsimp only; simp; omega)).1
        have hobj := (c.ambientChart.left.app ⟨op c.ambientBase.left⟩).toFunctor.obj
          ⟨⟨𝟙 c.ambientBase.left⟩⟩
        obtain ⟨⟨U, x⟩, hx⟩ := hobj
        have hx' : U.left = c.ambientBase.left := hx
        exact (hempty U (by rw [hx']; exact hne)).false x
      · haveI : IsEmpty ↥c.ambientBase.left := ⟨fun x => hne ⟨x⟩⟩
        haveI : IsEmpty ↥c.ambientCurve.left := ⟨fun x => hne ⟨c.ambientProj.left x⟩⟩
        have : IsIso c.ambientProj.left := inferInstance
        have : GeometricallyConnected c.ambientProj.left := by
          rw [geometricallyConnected_iff, geometrically_iff_forall_fiberToSpecResidueField]
          exact fun y => isEmptyElim y
        refine ⟨?_⟩
        rw [TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField]
        exact ⟨inferInstance, inferInstance, fun y => (IsEmpty.false y).elim⟩
  let ω : c.ambientCurve.left.Modules :=
    schemeNodalDualizingLine (𝟙 c.ambientBase.left) c.ambientProj.left c.ambientProj.left
      (Category.comp_id _)
  have hωrank : IsFiniteLocallyFreeOfRank.{0, 0, 0} ω 1 := by
    have hinv := schemeNodalDualizingLine_isInvertible (𝟙 c.ambientBase.left) c.ambientProj.left
      c.ambientProj.left (Category.comp_id _)
    obtain ⟨q, hq⟩ := hinv.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ⟨?_⟩⟩
    haveI : Nonempty (q.generators i).I := hq.basisNonempty i
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    haveI : Unique (q.generators i).I :=
      ⟨⟨(hq.basisNonempty i).some⟩, fun a => Subsingleton.elim a _⟩
    exact Equiv.ofUnique (q.generators i).I (Fin 1)
  have hωsmooth : Nonempty ((Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj ω ≅
      (Scheme.Modules.restrictFunctor c.ambientProj.left.smoothLocus.ι).obj
        Ω(c.ambientProj.left)) := by
    have e1 := schemeNodalDualizingLine_smoothLocusIso (𝟙 c.ambientBase.left) c.ambientProj.left
      c.ambientProj.left (Category.comp_id _)
    have isoA : (schemeDifferentialPair c.ambientProj.left).1 ≅ Ω(c.ambientProj.left) :=
      Stacks.Sheaves.Differentials.moduleOfDifferentialsIsoOfSite _ _ _ ≪≫
        eqToIso (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsOfSite_eq_moduleOfDifferentials
          _ _ (Stacks.AlgebraicGeometry.inverseImageStructureMap c.ambientProj.left))
    have e2 : (Scheme.Modules.pullback c.ambientProj.left.smoothLocus.ι).obj
          Ω(c.ambientProj.left) ≅
        (schemeDifferentialPair (c.ambientProj.left.smoothLocus.ι ≫ c.ambientProj.left)).1 :=
      (Scheme.Modules.pullback c.ambientProj.left.smoothLocus.ι).mapIso isoA.symm ≪≫
        (schemeDifferentialPair_etaleSource c.ambientProj.left
          c.ambientProj.left.smoothLocus.ι).choose
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback c.ambientProj.left.smoothLocus.ι).app ω ≪≫
      e1 ≪≫ e2.symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback c.ambientProj.left.smoothLocus.ι).app
        Ω(c.ambientProj.left)).symm⟩
  exact ⟨ω, hωrank, hωsmooth, ⟨schemeNodalDualizingLineBaseChangeIso hpre c.pull⟩⟩

end HodgeAtoms
