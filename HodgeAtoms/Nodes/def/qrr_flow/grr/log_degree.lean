module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.fibre_trivial_pushforward
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.cohomology_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- The log dualizing line of a genus-zero pointed prestable family over `ℂ`
has Euler-characteristic degree `-2 + (number of special points)` on the
normalization of every irreducible component: the nodal dualizing line
contributes `2g - 2` plus the node branches (here `g = 0`), and the dual of
the marking divisor contributes the marked points, disjoint from the nodes. -/
theorem qrrFlowGRRLogDegree {n : ℕ} (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (h : GenusZero P.toBase) (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ P.toBase⟩
    let ω := (schemeNodalDualizingDescent (𝟙 _) P.toBase P.toBase (Category.comp_id _)).1
    let I := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    let L := InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)
    InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) =
      -2 + (HodgeAtoms.specialPointCount P hv.1.genericPoint : ℤ) := by
  classical
  set η : P.total := hv.1.genericPoint with hηdef
  set g := P.total.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ P.toBase⟩
  letI : P.total.Over (Spec (.of ℂ)) := ⟨P.toBase⟩
  haveI : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField ℂ P.toBase η
  haveI : IsProper (g.normalization ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (ν ≫ P.toBase))
  haveI : IsProper (P.total ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper P.toBase)
  haveI : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (ν ≫ P.toBase)
  have hdimle : topologicalKrullDim g.normalization ≤ 1 :=
    normalization_component_dim_le_one P.toBase v hv
  haveI : FiniteDimensional ℂ
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField ℂ P.toBase η
  set ωC := (schemeNodalDualizingDescent (𝟙 _) P.toBase P.toBase
    (Category.comp_id _)).1 with hωCdef
  set IC := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    with hICdef
  -- Genus zero of the normalization (component_geometry, lines 125-171).
  have hgenus0 : g.normalization.genus ℂ = 0 := by
    have hZ : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit
          (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).ringCatSheaf) 1) :=
      h ℂ (𝟙 (Spec (.of ℂ)))
    haveI : IsIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of ℂ)))) := inferInstance
    letI : (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).Over (Spec (.of ℂ)) :=
      ⟨Limits.pullback.snd _ _⟩
    let φ : Limits.pullback P.toBase (𝟙 (Spec (.of ℂ))) ≅ P.total :=
      asIso (Limits.pullback.fst _ _)
    haveI : φ.hom.IsOver (Spec (.of ℂ)) := ⟨by
      show Limits.pullback.fst P.toBase (𝟙 (Spec (.of ℂ))) ≫ P.toBase =
        Limits.pullback.snd P.toBase (𝟙 (Spec (.of ℂ)))
      rw [Limits.pullback.condition]
      simp⟩
    obtain ⟨e⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso ℂ φ 1
    haveI hZtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ))))).obj 1) := by
      rw [InvertibleSheaf.trivial_obj]
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit
          (Limits.pullback P.toBase (𝟙 (Spec (.of ℂ)))).ringCatSheaf) 1).mpr hZ
    haveI hPtriv : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial P.total).obj 1) :=
      ⟨fun a b ↦ by
        have hab : e.symm a = e.symm b := Subsingleton.elim _ _
        calc a = e (e.symm a) := (LinearEquiv.apply_symm_apply e a).symm
          _ = e (e.symm b) := by rw [hab]
          _ = b := LinearEquiv.apply_symm_apply e b⟩
    have hPunit : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit P.total.ringCatSheaf) 1) := by
      have htriv := hPtriv
      rw [InvertibleSheaf.trivial_obj] at htriv
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf) 1).mp htriv
    have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
      ℂ P.toBase hPunit hv
    have h0 : g.normalization.genus ℂ = 0 := by
      rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
        Scheme.Modules.finrank_cohomology_congr ℂ
          (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1]
      let := Scheme.Modules.cohomologyBaseModule ℂ g.normalization
        (SheafOfModules.unit g.normalization.ringCatSheaf) 1
      haveI := hsub
      exact Module.finrank_zero_of_subsingleton
    exact h0
  -- Node branches and marked points on the normalization (fiber_degree 627-657).
  let SNode : Set g.normalization := {x : g.normalization | ν x ∉ P.toBase.smoothLocus}
  let SMark : Set g.normalization :=
    {x : g.normalization | ∃ j : Fin n, ν x ∈ Set.range (P.marking j)}
  have hDisj : Disjoint SNode SMark := by
    rw [Set.disjoint_left]
    intro x hxNode hxMark
    rcases hxMark with ⟨j, hj⟩
    exact hxNode (P.range_marking_subset_smoothLocus j hj)
  have hFinNode : SNode.Finite := by
    have hfinC : ((P.toBase.smoothLocus : Set P.total)ᶜ).Finite :=
      Scheme.finite_compl_smoothLocus P.total
        P.prestableFamily.atWorstNodalOfRelativeDimensionOne
    have hEq : SNode = ν ⁻¹' ((P.toBase.smoothLocus : Set P.total)ᶜ) := rfl
    rw [hEq]
    exact ν.finite_preimage hfinC
  have hFinMark : SMark.Finite := by
    have hfinRange : (⋃ j : Fin n, Set.range (P.marking j)).Finite :=
      Set.finite_iUnion fun j ↦ Set.finite_range _
    have hsub : SMark ⊆ ν ⁻¹' (⋃ j : Fin n, Set.range (P.marking j)) := by
      rintro x ⟨j, hj⟩
      exact Set.mem_iUnion_of_mem j hj
    exact (ν.finite_preimage hfinRange).subset hsub
  have hspec : specialPointCount P η = SNode.ncard + SMark.ncard := by
    have hunion : SNode ∪ SMark =
        {x : g.normalization | ν x ∉ P.toBase.smoothLocus ∨
          ∃ i : Fin n, ν x ∈ Set.range (P.marking i)} := by
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [← Set.ncard_union_eq hDisj hFinNode hFinMark, hunion]
    unfold specialPointCount
    rfl
  -- Degrees of the two factors (fiber_degree 618-626).
  have hω : ((InvertibleSheaf.pullback ν).obj ωC).eulerDegree ℂ =
      -2 + (SNode.ncard : ℤ) := by
    have hdeg := nodal_dualizing_pullback_component_degree ℂ P.total P.toBase v hv
    dsimp only at hdeg
    rw [show (P.total.fromSpecResidueField hv.1.genericPoint).normalization.genus ℂ = 0
      from hgenus0] at hdeg
    simpa using hdeg
  have hMark : ((InvertibleSheaf.pullback ν).obj
      (InvertibleSheaf.dual IC)).eulerDegree ℂ = (SMark.ncard : ℤ) := by
    have hdeg := marking_divisor_pullback_component_degree ℂ n P v hv
    dsimp only at hdeg
    exact hdeg
  -- Split the log degree over the tensor product.
  have hsplit : ((InvertibleSheaf.pullback ν).obj
        (InvertibleSheaf.tensorProduct ωC (InvertibleSheaf.dual IC))).eulerDegree ℂ =
      ((InvertibleSheaf.pullback ν).obj ωC).eulerDegree ℂ +
        ((InvertibleSheaf.pullback ν).obj (InvertibleSheaf.dual IC)).eulerDegree ℂ := by
    rw [InvertibleSheaf.eulerDegree_congr ℂ ((ObjectProperty.ι _).mapIso
      (InvertibleSheaf.pullbackTensorProductIso ν ωC (InvertibleSheaf.dual IC)))]
    exact HilbertGraph.eulerDegree_tensorProduct_of_dim_le_one hdimle _ _
  have key : ((InvertibleSheaf.pullback ν).obj
        (InvertibleSheaf.tensorProduct ωC (InvertibleSheaf.dual IC))).eulerDegree ℂ =
      -2 + (specialPointCount P η : ℤ) := by
    rw [hsplit, hω, hMark, hspec]
    push_cast
    ring
  exact key

end HodgeAtoms
