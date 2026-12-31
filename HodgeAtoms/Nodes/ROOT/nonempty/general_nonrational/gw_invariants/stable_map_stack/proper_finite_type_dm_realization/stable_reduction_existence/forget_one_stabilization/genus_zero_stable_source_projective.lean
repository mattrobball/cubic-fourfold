module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.is_grothendieck_projective_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.forgotten_polarization_degrees
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_by_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_fibre_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- The source curve of a stable genus-zero prestable map to a Grothendieck projective
target is itself Grothendieck projective over the base: the polarization of the map pulls back
to degree at least one on every component of every geometric fibre, so its section map contracts
nothing (P4 + P5a) and lands the curve as a closed subscheme of a projective bundle. -/
theorem isGrothendieckProjective_curve_toBase_of_isStableMap_genusZero
    {S V : Scheme.{u}} (q : V ⟶ S) {k : ℕ} [IsSeparated q] [IsGrothendieckProjective q]
    (F : PrestableMap q k) (hF : PrestableMap.IsStableMap F) (hg : Stack.GenusZero F.curve.toBase) :
    IsGrothendieckProjective F.curve.toBase := by
  classical
  let π := F.curve.toBase
  obtain ⟨H, hH⟩ := exists_fibrewiseVeryAmple_of_isGrothendieckProjective q
  let L' : InvertibleSheaf F.curve.total := stableMapPolarization F.curve F.map H
  -- Helper: geometric fibre setup for `F` (mirrors the fibre analysis in
  -- `forgotten_polarization_degrees.lean`, for the `k + 1`-pointed polarization `L'`).
  have hSetup : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let Fs := F.pullback s
      let Vs := pullback q s
      letI : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
      let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
      IsVeryAmple K Vs Hs ∧
      Stack.GenusZero Fs.curve.toBase ∧
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π s)).obj L' ≅
        stableMapPolarization Fs.curve Fs.map Hs) := by
    intro K _ _ s
    dsimp only
    let Fs := F.pullback s
    let Vs := pullback q s
    letI : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
    let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
    have hneVs : Nonempty Vs := by
      have hconn : ConnectedSpace ↥(pullback π s) :=
        GeometricallyConnected.geometrically_connectedSpace s _ _
          (IsPullback.of_hasPullback π s)
      obtain ⟨x⟩ := hconn.toNonempty
      refine ⟨pullback.lift (pullback.fst π s ≫ F.map) (pullback.snd π s) ?_ x⟩
      rw [Category.assoc, F.w, Limits.pullback.condition]
    have hHs : IsVeryAmple K Vs Hs := hH K s hneVs
    have hgFs : Stack.GenusZero Fs.curve.toBase :=
      hg.of_isPullback (IsPullback.of_hasPullback F.curve.toBase s)
    have h1 : (InvertibleSheaf.pullback (pullback.fst π s)).obj L' ≅
        stableMapPolarization Fs.curve (pullback.fst π s ≫ F.map) H :=
      Stack.stableMapPolarizationPullbackIso F.curve Fs.curve
        (IsPullback.of_hasPullback π s)
        (fun i => PointedPrestableFamily.pullback_marking_fst F.curve s i)
        rfl H
    have h2 : stableMapPolarization Fs.curve Fs.map Hs ≅
        stableMapPolarization Fs.curve (pullback.fst π s ≫ F.map) H := by
      dsimp only [stableMapPolarization]
      refine InvertibleSheaf.tensorProductCongrRight ?_
      let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
      have hHs3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hs Hs) Hs ≅
          (InvertibleSheaf.pullback (pullback.fst q s)).obj H₃ :=
        (InvertibleSheaf.tensorProductCongrLeft
          (InvertibleSheaf.pullbackTensorProductIso (pullback.fst q s) H H).symm) ≪≫
          (InvertibleSheaf.pullbackTensorProductIso (pullback.fst q s)
            (InvertibleSheaf.tensorProduct H H) H).symm
      have hf_eq : Fs.map ≫ pullback.fst q s = pullback.fst π s ≫ F.map :=
        F.pullback_map_fst s
      let ePull3 : ((InvertibleSheaf.pullback Fs.map).obj
          ((InvertibleSheaf.pullback (pullback.fst q s)).obj H₃)).obj ≅
          ((InvertibleSheaf.pullback (pullback.fst π s ≫ F.map)).obj H₃).obj :=
        (Scheme.Modules.pullbackComp Fs.map (pullback.fst q s)).app H₃.obj ≪≫
          (Scheme.Modules.pullbackCongr hf_eq).app H₃.obj
      let ePull3Inv : (InvertibleSheaf.pullback Fs.map).obj
          ((InvertibleSheaf.pullback (pullback.fst q s)).obj H₃) ≅
          (InvertibleSheaf.pullback (pullback.fst π s ≫ F.map)).obj H₃ :=
        { hom := ObjectProperty.homMk ePull3.hom
          inv := ObjectProperty.homMk ePull3.inv
          hom_inv_id := by apply ObjectProperty.hom_ext; exact ePull3.hom_inv_id
          inv_hom_id := by apply ObjectProperty.hom_ext; exact ePull3.inv_hom_id }
      exact ((InvertibleSheaf.pullback Fs.map).mapIso hHs3) ≪≫ ePull3Inv
    exact ⟨hHs, hgFs, ⟨h1 ≪≫ h2.symm⟩⟩
  -- Degree at least one on the normalization of every component of every geometric fibre.
  have hcomp : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
      let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
        ((InvertibleSheaf.pullback (pullback.fst π s)).obj L')) := by
    intro K _ _ s v hv
    dsimp only
    obtain ⟨hHs, hgFs, ⟨ePol⟩⟩ := hSetup K s
    let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
    let Fs := F.pullback s
    let Vs := pullback q s
    letI : Vs.Over (Spec (.of K)) := ⟨pullback.snd q s⟩
    let Hs : InvertibleSheaf Vs := (InvertibleSheaf.pullback (pullback.fst q s)).obj H
    have hEqA : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L')) =
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          (stableMapPolarization Fs.curve Fs.map Hs)) :=
      InvertibleSheaf.eulerDegree_congr K
        ((ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback ν).mapIso ePol))
    rw [hEqA]
    exact stableMapPolarization_componentDegree_pos k Fs.curve Fs.map Fs.w Hs hHs hgFs
      (hF.pullback s) v hv
  have hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L')) := by
    intro K _ _ s v hv
    exact (zero_lt_one.trans_le (hcomp K s v hv)).le
  have hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L') := by
    intro K _ _ s
    letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    have hconn : ConnectedSpace ↥(pullback π s) :=
      GeometricallyConnected.geometrically_connectedSpace s _ _
        (IsPullback.of_hasPullback π s)
    have hne : Nonempty ↥(pullback π s) := hconn.toNonempty
    have hneC : Nonempty (irreducibleComponents ↥(pullback π s)) :=
      TauCeti.nonempty_irreducibleComponents_iff.mpr hne
    obtain ⟨v₀⟩ := hneC
    haveI : IsProper (pullback.snd π s) := inferInstance
    haveI : IsLocallyNoetherian (pullback π s) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π s)
    haveI : CompactSpace ↥(pullback π s) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd π s)
    haveI : IsNoetherian (pullback π s) := ⟨⟩
    haveI : Finite (irreducibleComponents ↥(pullback π s)) :=
      finite_irreducibleComponents_of_isNoetherian
    letI : Fintype (irreducibleComponents ↥(pullback π s)) := Fintype.ofFinite _
    have hsum := nodal_euler_degree_sum_normalizations K (pullback π s)
      (pullback.snd π s) ((InvertibleSheaf.pullback (pullback.fst π s)).obj L')
    rw [hsum]
    dsimp only
    have hterm_nonneg : ∀ (w : irreducibleComponents ↥(pullback π s)),
        0 ≤ let g := (pullback π s).fromSpecResidueField w.property.1.genericPoint
            letI : g.normalization.Over (Spec (.of K)) :=
              ⟨g.fromNormalization ≫ pullback.snd π s⟩
            InvertibleSheaf.eulerDegree K
              ((InvertibleSheaf.pullback g.fromNormalization).obj
                ((InvertibleSheaf.pullback (pullback.fst π s)).obj L')) := by
      intro w
      have h1 := hcomp K s w.1 w.2
      dsimp only at h1 ⊢
      exact (zero_lt_one.trans_le h1).le
    have h1 := Finset.single_le_sum (fun w _ => hterm_nonneg w) (Finset.mem_univ v₀)
    have h2 := hcomp K s v₀.1 v₀.2
    dsimp only at h2
    exact h2.trans h1
  -- Apply the contraction and conclude it is an isomorphism.
  have hgenusπ : Stack.GenusZero π := hg
  obtain ⟨Y, p, c, hc, i, j, hp, hflat, hfp, hsurj, hi, hj2, hj, hcapp, hHdeg⟩ :=
    exists_contraction_of_componentDegree_nonneg_closedImmersion π hgenusπ L' hnonneg hpos
  have hno : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
      (v : Set ↥(pullback π s)), v ∈ irreducibleComponents ↥(pullback π s) →
        ¬ ((pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)) ''
            v).Subsingleton := by
    intro K _ _ s v hv hSub
    rw [hHdeg K s v hv] at hSub
    dsimp only at hSub
    have h1 := hcomp K s v hv
    dsimp only at h1
    omega
  have hciso : IsIso c := isIso_of_no_contracted_component_on_fibres π p c hc hcapp hno
  have hproperπ : IsProper π := inferInstance
  have hacy := Stack.genusZero_acyclic_pushforward π hgenusπ L' hnonneg
  have hqcE' : ((Scheme.Modules.pushforward π).obj L'.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hacy.1
  have hftE' : ((Scheme.Modules.pushforward π).obj L'.obj).IsFiniteType := by
    obtain ⟨qft, -, hq⟩ :=
      (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        ((Scheme.Modules.pushforward π).obj L'.obj)).mp hacy.1
    exact qft.isFiniteType
  -- The closed immersion into the projective bundle of the pushforward of `L'`:
  -- `j` is the contraction followed by the closed immersion `i` of `Y`, and `c` is an
  -- isomorphism, so `j` is a closed immersion with `j ≫ (π_* L').projectiveBundleπ = π`.
  have hclosed : IsClosedImmersion j := by
    haveI := hciso
    haveI := hi
    rw [hj2]
    infer_instance
  exact ⟨(Scheme.Modules.pushforward π).obj L'.obj, hqcE', hftE', j, hclosed, hj⟩

end HodgeAtoms
