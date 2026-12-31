module
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.component_degree_sum_eq_one
import Hironaka.Algebra.RegularSmooth.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.noncontracted_component_degree_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.reducible_genus_zero_no_marks
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import TauCeti.Topology.NoetherianSpace.IrreducibleComponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.RingTheory.Ideal.AssociatedGraded

import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.o1_fiber_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.geometric_fiber_irreducible_no_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edge_count_eq_components_sub_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»
import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.RingEquiv
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


/-- A geometric fibre of a genus-zero unmarked stable map of fibrewise `O(1)`-degree `1` into a
scheme `V` over `C` isomorphic to the projective line is an isomorphism: the source fibre is
irreducible by `geometricFiberIrreducibleNoMarks`, smooth since genus zero excludes nodes in
irreducible arithmetic genus zero, and a degree-one morphism of proper curves over an
algebraically closed field is an isomorphism. -/
@[blueprint "degree_one_fiber_map_is_iso"]
theorem degreeOneFiberMapIsIso (N : ℕ) (V : Over (Spec (CommRingCat.of ℂ)))
    (i : V ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] (hi : IsIso i) (hN : N = 1)
    (S : Over (Spec (CommRingCat.of ℂ)))
    (f : TauCeti.AlgebraicGeometry.PrestableMap (pullback.snd V.hom S.hom) 0)
    (hGenusZero : Stack.GenusZero f.curve.toBase)
    (hStab : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap f)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (g : Spec (CommRingCat.of Ω) ⟶ S.left)
    (h_fiber_deg :
      HilbertGraph.fiberEulerDegree f.curve.toBase
        (f.map ≫ pullback.fst V.hom S.hom)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
        Ω g = 1) :
    IsIso (f.pullback g).map := by
  classical
  let FΩ := f.pullback g
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  have : IsLocallyNoetherian (Spec (CommRingCat.of Ω)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  have : IsLocallyNoetherian FΩ.curve.total :=
    LocallyOfFiniteType.isLocallyNoetherian FΩ.curve.toBase
  have : CompactSpace FΩ.curve.total :=
    QuasiCompact.compactSpace_of_compactSpace FΩ.curve.toBase
  have : IsNoetherian FΩ.curve.total := {}
  have hFinIrr : (irreducibleComponents FΩ.curve.total).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let s : Finset (TopologicalSpace.Closeds FΩ.curve.total) :=
    hFinIrr.toFinset.attach.image fun E =>
      ⟨E.1, isClosed_of_mem_irreducibleComponents E.1 (hFinIrr.mem_toFinset.mp E.2)⟩
  have hs_mem : ∀ E : TopologicalSpace.Closeds FΩ.curve.total,
      E ∈ s ↔ (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total := by
    intro E
    simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨Z, hZ, hEq⟩; cases E; cases hEq; exact hZ
    · intro hE; exact ⟨E.1, hE, by cases E; rfl⟩
  have hs_nonempty : s.Nonempty := by
    obtain ⟨x⟩ : Nonempty FΩ.curve.total := FΩ.curve.toBase.surjective.nonempty
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    exact ⟨⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩, (hs_mem _).mpr hZ⟩
  have hs_cover : s.sup id = ⊤ := by
    apply top_unique
    intro x _
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    let Zc : TopologicalSpace.Closeds FΩ.curve.total :=
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
    exact (Finset.le_sup (f := id) ((hs_mem Zc).mpr hZ)) (mem_irreducibleComponent : x ∈ Z)
  have h_nodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      f.curve.toBase Ω g
  have hRedD : AlgebraicGeometry.IsReduced FΩ.curve.total := h_nodal.1
  have hDimD : ∀ Z ∈ irreducibleComponents FΩ.curve.total,
      topologicalKrullDim {x : FΩ.curve.total // x ∈ Z} = 1 := h_nodal.2.1
  have hCompletedD : ∀ (x : FΩ.curve.total), IsClosed ({x} : Set FΩ.curve.total) →
      ∀ [_hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime]
        [A : Algebra Ω (FΩ.curve.total.presheaf.stalk x)],
      A = RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
          (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) →
      (Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω)) ∨
        Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x))
          (MvPowerSeries (Fin 2) Ω ⧸
            Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := Ω) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := Ω) 1} :
                Set (MvPowerSeries (Fin 2) Ω))))) := by
    intro x hx _ A hA; subst hA; exact h_nodal.2.2 x hx
  have hCompletedNew : ∀ (x : FΩ.curve.total),
      (x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))) ∨
      (IsClosed ({x} : Set FΩ.curve.total) →
        Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
          (FΩ.curve.total.presheaf.stalk x) ≃+* PowerSeries Ω)) := by
    intro x
    by_cases hmem : x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))
    · exact Or.inl hmem
    · refine Or.inr fun hx => ?_
      have hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := (FΩ.curve.toBase x).isPrime
      let _hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := hPrime
      let _hAlg : Algebra Ω (FΩ.curve.total.presheaf.stalk x) :=
        RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
            (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal))))
      rcases hCompletedD x hx rfl with hsmooth | hnode
      · exact hsmooth.map AlgEquiv.toRingEquiv
      · exact False.elim (hmem ⟨⟨x, hx, hnode⟩, rfl⟩)
  let aΩ : TauCeti.AlgebraicGeometry.LineBundleClass
      (pullback (pullback.snd V.hom S.hom) g) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)
  have hFΩ_deg : FΩ.degree Ω aΩ = 1 := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.degree_def]
    have hmap : FΩ.map ≫ pullback.fst (pullback.snd V.hom S.hom) g ≫
        pullback.fst V.hom S.hom =
        pullback.fst f.curve.toBase g ≫ f.map ≫ pullback.fst V.hom S.hom := by
      dsimp only [FΩ]
      rw [← Category.assoc, TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst]
      exact Category.assoc (pullback.fst f.curve.toBase g) f.map (pullback.fst V.hom S.hom)
    have hpb :
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback FΩ.map aΩ =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (pullback.fst f.curve.toBase g ≫ f.map ≫ pullback.fst V.hom S.hom)).obj H) := by
      dsimp only [aΩ]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hmap]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ H
    rw [hpb]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk Ω _).trans h_fiber_deg
  haveI : IrreducibleSpace FΩ.curve.total :=
    geometricFiberIrreducibleNoMarks _ V i S f hGenusZero hStab Ω g h_fiber_deg
  haveI : ConnectedSpace FΩ.curve.total :=
    AlgebraicGeometry.GeometricallyConnected.connectedSpace_of_subsingleton
      (f := FΩ.curve.toBase)
  haveI hInt : IsIntegral FΩ.curve.total := isIntegral_of_irreducibleSpace_of_isReduced _
  have hmem_univ : (Set.univ : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total :=
    ⟨IrreducibleSpace.isIrreducible_univ _, fun t _ _ => Set.subset_univ t⟩
  have hdim1 : topologicalKrullDim FΩ.curve.total = 1 := by
    have h1 := hDimD _ hmem_univ
    rw [← h1]
    exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq.symm
  -- The dual graph has no edges: genus zero and irreducible force the ordinary node locus empty.
  classical
  let Dd : Scheme.{0} := FΩ.curve.total
  let ρ : Dd ⟶ Spec (CommRingCat.of Ω) := FΩ.curve.toBase
  let _ : Dd.Over (Spec (CommRingCat.of Ω)) := ⟨ρ⟩
  have : IsProper (Dd ↘ Spec (CommRingCat.of Ω)) := inferInstanceAs (IsProper FΩ.curve.toBase)
  have : CharZero Ω := by
    let : Algebra ℂ Ω := (Spec.preimage (g ≫ S.hom)).hom.toAlgebra
    exact charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  have hD_pure : TauCeti.IsPureDimensional 1 Dd := TauCeti.isPureDimensional_iff.mpr hDimD
  have hpa : arithmeticGenus Ω Dd (pure_dimension_one_bound Dd hD_pure) = 0 :=
    (arithmetic_genus_formula Ω Dd hD_pure).2.2.mpr (hGenusZero Ω g)
  let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω Dd ρ
  let G := dualGraph Ω Dd ρ hDimD hCompletedD
  have hCardEdge : Nat.card G.edgeSet + 1 = Nat.card G.vertexSet :=
    genusZeroNodeEdgeCountEqComponentsSubOne Ω Dd hD_pure hDimD hCompletedD hpa
  have hDualConn := dualGraphConnected Ω Dd ρ inferInstance isConnected_univ hDimD hCompletedD
  haveI : Finite (irreducibleComponents Dd) := Finite.of_finite_univ hDualConn.1
  haveI : Finite Q := Finite.of_finite_univ hDualConn.2.1
  letI : Fintype (irreducibleComponents Dd) := Fintype.ofFinite _
  letI : Fintype Q := Fintype.ofFinite _
  have hVcard : Fintype.card (irreducibleComponents Dd) = 1 := by
    have huniq : ∀ Z₁ Z₂ : irreducibleComponents Dd, Z₁ = Z₂ := by
      rintro ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩
      apply Subtype.ext
      have e1 : Z₁ = Set.univ :=
        hZ₁.eq_of_le (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ _)
      have e2 : Z₂ = Set.univ :=
        hZ₂.eq_of_le (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ _)
      exact e1.trans e2.symm
    exact Fintype.card_eq_one_iff.mpr ⟨⟨Set.univ, hmem_univ⟩, fun y => huniq y _⟩
  have hQcard : Fintype.card Q = 0 := by
    have hV : Nat.card G.vertexSet = Fintype.card (irreducibleComponents Dd) := by
      have hv : G.vertexSet = Set.univ := rfl
      rw [hv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hE : Nat.card G.edgeSet = Fintype.card Q := by
      have he : G.edgeSet = Set.univ := rfl
      rw [he, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  haveI : IsEmpty Q := Fintype.card_eq_zero_iff.mp hQcard
  have hsmooth_closed : ∀ x : FΩ.curve.total, IsClosed ({x} : Set FΩ.curve.total) →
      x ∈ FΩ.curve.toBase.smoothLocus := by
    intro x hx
    rcases hCompletedNew x with hmem | hsm
    · obtain ⟨q, -⟩ := hmem
      exact (IsEmpty.false q).elim
    · obtain ⟨e⟩ := hsm hx
      have hreg : IsRegularLocalRing
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) :=
        (RingEquiv.isRegularLocalRing_iff e).mpr inferInstance
      exact mem_smoothLocus_of_regular_completedStalk Ω FΩ.curve.total FΩ.curve.toBase x hreg
  have hsmooth_top : ∀ x : FΩ.curve.total, x ∈ FΩ.curve.toBase.smoothLocus := by
    intro x
    by_cases hx : IsClosed ({x} : Set FΩ.curve.total)
    · exact hsmooth_closed x hx
    · by_contra hxU
      haveI : JacobsonSpace FΩ.curve.total := LocallyOfFiniteType.jacobsonSpace FΩ.curve.toBase
      have hopen : IsOpen (FΩ.curve.toBase.smoothLocus : Set FΩ.curve.total) :=
        FΩ.curve.toBase.isOpen_smoothLocus
      obtain ⟨y, hy_mem, hy_closed⟩ := nonempty_inter_closedPoints
        (Z := (FΩ.curve.toBase.smoothLocus : Set FΩ.curve.total)ᶜ) ⟨x, hxU⟩
        (isClosed_compl_iff.mpr hopen).isLocallyClosed
      exact hy_mem (hsmooth_closed y hy_closed)
  have hsmooth : Smooth FΩ.curve.toBase := by
    have htop : FΩ.curve.toBase.smoothLocus = ⊤ :=
      eq_top_iff.mpr fun x _ => hsmooth_top x
    rwa [Scheme.Hom.smoothLocus_eq_top_iff] at htop
  have : Stacks.AlgebraicGeometry.IsCurve Ω FΩ.curve.toBase :=
    { topologicalKrullDim_eq_one := hdim1 }
  have : Stacks.AlgebraicGeometry.IsNormal FΩ.curve.total :=
    Stacks.AlgebraicGeometry.isNormal_of_smooth_over_field FΩ.curve.toBase
  subst hN
  -- The target fibre is a base change of the projective line.
  let baseΩ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of ℂ) := g ≫ S.hom
  let T : Scheme.{0} := pullback (pullback.snd V.hom S.hom) g
  let πY : T ⟶ Spec (CommRingCat.of Ω) := pullback.snd (pullback.snd V.hom S.hom) g
  let : T.Over (Spec (CommRingCat.of Ω)) := ⟨πY⟩
  have : IsIso i.left := Functor.map_isIso (Over.forget _) i
  have : IsProper V.hom := by
    have hP1 : IsProper (standardProjectiveO1 1).1.hom := by
      change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ))
      rw [Proj.toSpecCoeff_def]
      exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec 1 ℂ))
    have h : IsProper (i.left ≫ (standardProjectiveO1 1).1.hom) := inferInstance
    rwa [Over.w i] at h
  let r : T ⟶ (standardProjectiveO1 1).1.left :=
    (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom) ≫ i.left
  have sq : IsPullback r πY (standardProjectiveO1 1).1.hom baseΩ := by
    have sq₁ : IsPullback
        (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom) πY V.hom baseΩ :=
      (IsPullback.of_hasPullback (pullback.snd V.hom S.hom) g).paste_horiz
        (IsPullback.of_hasPullback V.hom S.hom)
    have sq₂ : IsPullback i.left V.hom (standardProjectiveO1 1).1.hom
        (𝟙 (Spec (CommRingCat.of ℂ))) :=
      IsPullback.of_horiz_isIso ⟨by rw [Over.w i, Category.comp_id]⟩
    have h := sq₁.paste_horiz sq₂
    rwa [Category.comp_id] at h
  obtain ⟨hIntT, hdimT, hsmT, hprT, hdegr⟩ :=
    projectiveLine_baseChange_standardProjectiveO1 Ω r baseΩ sq
  have : IsIntegral T := hIntT
  have : Smooth πY := hsmT
  have : IsProper πY := hprT
  have : QuasiCompact πY := inferInstanceAs
    (QuasiCompact (pullback.snd (pullback.snd V.hom S.hom) g))
  have : LocallyOfFiniteType πY := hprT.toLocallyOfFiniteType
  have : LocallyOfFiniteType (pullback.snd (pullback.snd V.hom S.hom) g) :=
    hprT.toLocallyOfFiniteType
  have : Stacks.AlgebraicGeometry.IsCurve Ω πY := { topologicalKrullDim_eq_one := hdimT }
  have : Stacks.AlgebraicGeometry.IsNormal T :=
    Stacks.AlgebraicGeometry.isNormal_of_smooth_over_field πY
  let Ht : TauCeti.AlgebraicGeometry.InvertibleSheaf T :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom)).obj H
  have hdegY : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree Ω Ht = 1 := by
    have hiso : Ht ≅ (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback r).obj
        (standardProjectiveO1 1).2 :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
        (pullback.fst (pullback.snd V.hom S.hom) g ≫ pullback.fst V.hom S.hom) i.left).app
        (standardProjectiveO1 1).2
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr Ω
      ((ObjectProperty.ι _).mapIso hiso)]
    exact hdegr
  have hdegX : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree Ω
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback FΩ.map).obj Ht) = 1 := by
    have h1 := TauCeti.AlgebraicGeometry.PrestableMap.degree_def Ω FΩ aΩ
    have haΩ : aΩ = TauCeti.AlgebraicGeometry.LineBundleClass.mk Ht :=
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ H
    have h2 : TauCeti.AlgebraicGeometry.LineBundleClass.pullback FΩ.map aΩ =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback FΩ.map).obj Ht) := by
      rw [haΩ]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ Ht
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk, ← h2, ← h1]
    exact hFΩ_deg
  have hnc : ¬ ∃ y : T, ∀ x, FΩ.map x = y := by
    rintro ⟨y, hy⟩
    have hcontr : FΩ.IsContractedComponent
        ((⊤ : TopologicalSpace.Closeds FΩ.curve.total) : Set FΩ.curve.total) :=
      FΩ.isContractedComponent_iff.mpr ⟨by simpa using hmem_univ, by
        rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩
        rw [hy x, hy x']⟩
    have h0 := TauCeti.AlgebraicGeometry.PrestableMap.IsContractedComponent.componentDegree_eq_zero
      Ω FΩ (E := ⊤) hcontr aΩ
    rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_top, hFΩ_deg] at h0
    exact one_ne_zero h0
  have : IsDominant FΩ.map :=
    Stacks.AlgebraicGeometry.isDominant_of_not_constant Ω FΩ.curve.toBase πY FΩ.map hnc
  have : LocallyOfFiniteType FΩ.map :=
    Stacks.AlgebraicGeometry.locallyOfFiniteType_of_isCurve_comp Ω FΩ.curve.toBase πY FΩ.map FΩ.w
  have hdegOver : Stacks.AlgebraicGeometry.degreeOver FΩ.map = 1 := by
    have hrk : ∀ (Z : Scheme.{0}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z),
        Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 ∧
          Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf
            Z.ringCatSheaf.property L.obj := by
      intro Z L
      have h1 := HodgeAtoms.Stack.isFiniteLocallyFreeOfRank_of_forall_rank_eq
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree Z).obj L) 1
        (fun t => TauCeti.AlgebraicGeometry.InvertibleSheaf.rank_toFiniteLocallyFree_apply L t)
      have h2 : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L.obj :=
        (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one Z L.obj).mpr h1
      exact ⟨h1,
        Stacks.InvertibleBridge.algebraicGeometryIsInvertible_of_stacksIsInvertible⟩
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank Ht.obj 1 :=
      (hrk T Ht).1
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible T.presheaf
        T.ringCatSheaf.property Ht.obj := (hrk T Ht).2
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        ((Scheme.Modules.pullback FΩ.map).obj Ht.obj) 1 := by
      have h := (hrk _ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback FΩ.map).obj Ht)).1
      rwa [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] at h
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible FΩ.curve.total.presheaf
        FΩ.curve.total.ringCatSheaf.property ((Scheme.Modules.pullback FΩ.map).obj Ht.obj) := by
      have h := (hrk _ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback FΩ.map).obj Ht)).2
      rwa [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] at h
    have h := Stacks.AlgebraicGeometry.curveDegree_pullback_eq_degreeOver_mul Ω
      FΩ.curve.toBase πY FΩ.map FΩ.w hnc Ht.obj 1
    have hcdX : Stacks.AlgebraicGeometry.curveDegree Ω FΩ.curve.toBase
        (le_of_eq (Stacks.AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
          (f := FΩ.curve.toBase)))
        ((Scheme.Modules.pullback FΩ.map).obj Ht.obj) 1 = 1 := by
      rw [← Stacks.AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree]
      refine (HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub
        (k := Ω) (X := FΩ.curve.total) (le_of_eq hdim1) _).trans ?_
      have h3 := TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit Ω
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback FΩ.map).obj Ht)
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] at h3
      exact h3.symm.trans hdegX
    have hcdY : Stacks.AlgebraicGeometry.curveDegree Ω πY
        (le_of_eq (Stacks.AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one (f := πY)))
        Ht.obj 1 = 1 := by
      rw [← Stacks.AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree]
      refine (HodgeAtoms.BlowupCoefficientRings.invertibleCurveDegree_eq_eulerCharBelow_sub
        (k := Ω) (X := T) (le_of_eq hdimT) _).trans ?_
      exact (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit Ω Ht).symm.trans
        hdegY
    rw [hcdX, hcdY] at h
    have hcast : (Stacks.AlgebraicGeometry.degreeOver FΩ.map : ℤ) = 1 := by linarith [h]
    exact_mod_cast hcast
  exact Stacks.AlgebraicGeometry.isIso_of_degreeOver_eq_one FΩ.curve.toBase πY FΩ.map FΩ.w
    hdegOver

end HodgeAtoms
