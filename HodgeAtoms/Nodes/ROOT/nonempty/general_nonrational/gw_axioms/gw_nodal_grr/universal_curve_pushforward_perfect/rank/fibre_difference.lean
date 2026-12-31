module

public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.fibreAcyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_hilbert_polynomial
import HodgeAtoms.Nodes.finiteDimensional_cohomology_pullback_of_isProper
import StacksFrontier.AlgebraicGeometry.Modules.PullbackLocallySplit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Compute the index on a geometric fibre from the sections of the two generated terms. -/
theorem stableMap_fibre_finrank_sub
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank Y.scheme r)
    {a b : ℕ} (A : FiniteLocallyFreeSheaf.FixedRank Y.scheme a)
    (B : FiniteLocallyFreeSheaf.FixedRank Y.scheme b)
    (i : E.obj.obj ⟶ A.obj.obj) (p : A.obj.obj ⟶ B.obj.obj) (w : i ≫ p = 0)
    (hs : (ShortComplex.mk i p w).ShortExact)
    (hA : ∃ s : SheafOfModules.GeneratingSections (R := Y.scheme.ringCatSheaf) A.obj.obj,
      s.IsFiniteType)
    (hB : ∃ s : SheafOfModules.GeneratingSections (R := Y.scheme.ringCatSheaf) B.obj.obj,
      s.IsFiniteType)
    (K : Type) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (hdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      @ComplexPoint.secondCountableTopology Y.over _ _
        (SmoothOfRelativeDimension.smooth hd.choose Y.over.hom)
    let X := TopCat.of (ComplexPoint Y.over)
    let c := algebraicVectorBundleFirstChernClass Y.over hd.choose r E
    letI : ξ.of.obj.curve.total.Over (Spec (.of K)) := ⟨ξ.of.obj.curve.toBase⟩
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
    (Module.finrank K (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback f).obj A.obj.obj) 0) : ℤ) -
      Module.finrank K (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback f).obj B.obj.obj) 0) =
      r + (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β) := by
  classical
  dsimp only
  let C : Scheme.{0} := ξ.of.obj.curve.total
  let π : C ⟶ Spec (.of K) := ξ.of.obj.curve.toBase
  let f : C ⟶ Y.scheme := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  let : C.Over (Spec (.of K)) := ⟨π⟩
  have : IsProper (C ↘ Spec (.of K)) := show IsProper π from PrestableFamily.toIsProper
  have hdim : topologicalKrullDim C ≤ 1 :=
    HodgeAtoms.HilbertGraph.topologicalKrullDim_le_one_of_atWorstNodal π
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := π))
  let S : ShortComplex Y.scheme.Modules := ShortComplex.mk i p w
  haveI := isFiniteLocallyFreeOfRank_of_forall_rank_eq B.obj b B.rank_apply
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0,0,0}
      (R := Y.scheme.ringCatSheaf) S.X₃ :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      B.obj.obj b
  have hpb := Stacks.AlgebraicGeometry.Scheme.Modules.shortExact_map_pullback_of_isFiniteLocallyFree
    f S hs
  have hadd := Scheme.Modules.eulerCharBelow_eq_add K hpb 2
    (fun j _ _ => HodgeAtoms.finiteDimensional_cohomology_pullback_of_isProper
      (k := K) E.obj.obj f j)
    (fun j _ => HodgeAtoms.finiteDimensional_cohomology_pullback_of_isProper
      (k := K) A.obj.obj f j)
    (HodgeAtoms.HilbertGraph.subsingleton_cohomology_of_topologicalKrullDim_le_one
      (K := K) hdim ((Scheme.Modules.pullback f).obj E.obj.obj) le_rfl)
  have ha := (stableMap_fibre_finrank_eq Y n β a A hA K g ξ hdeg).trans
    (stableMap_fibre_eulerChar_eq Y n β a A K g ξ hdeg).symm
  have hb := (stableMap_fibre_finrank_eq Y n β b B hB K g ξ hdeg).trans
    (stableMap_fibre_eulerChar_eq Y n β b B K g ξ hdeg).symm
  refine Eq.trans ?_ (stableMap_fibre_eulerChar_eq Y n β r E K g ξ hdeg)
  rw [ha, hb]
  exact sub_eq_of_eq_add hadd

end HodgeAtoms.Stack
