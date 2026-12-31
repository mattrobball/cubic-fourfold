module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.finite_type_model_existence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.constant_map_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_iso
import StacksFrontier.AlgebraicGeometry.Scheme.ProjectiveLineAutomorphismFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.total_curve_reduced
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_degree_dichotomy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.residue_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import Mathlib.RingTheory.KrullDimension.Zero
import Hironaka.Scheme.Snc.TotalTransformOnCentre
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.OpenSubgroup

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.HilbertGraph
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

instance projectiveSpaceOverComplex_isNoetherian :
    IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left :=
  { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian
      (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
      (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) }

/-- In a Noetherian topological space every connected component is open. -/
theorem connectedComponent_isOpen_of_noetherianSpace {α : Type*}
    [TopologicalSpace α] [TopologicalSpace.NoetherianSpace α] (x : α) :
    IsOpen (connectedComponent x) := by
  classical
  have hfin : (irreducibleComponents α).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcompl : (connectedComponent x)ᶜ =
      ⋃₀ {E | E ∈ irreducibleComponents α ∧ ¬(E ∩ connectedComponent x).Nonempty} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sUnion]
    constructor
    · intro hy
      obtain ⟨E, hE, hyE⟩ :=
        Set.mem_sUnion.mp (sUnion_irreducibleComponents (X := α) ▸ Set.mem_univ y)
      refine ⟨E, ⟨hE, fun hInt => ?_⟩, hyE⟩
      obtain ⟨y₀, hy₀E, hy₀Z⟩ := hInt
      have hsub : E ⊆ connectedComponent y₀ :=
        hE.1.isPreirreducible.isPreconnected.subset_connectedComponent hy₀E
      rw [connectedComponent_eq_iff_mem.mpr hy₀Z] at hsub
      exact hy (hsub hyE)
    · rintro ⟨E, hmem, hyE⟩ hyZ
      obtain ⟨hE, hdisj⟩ := hmem
      exact hdisj ⟨y, hyE, hyZ⟩
  have hfincompl : IsClosed (⋃₀ {E | E ∈ irreducibleComponents α ∧
      ¬(E ∩ connectedComponent x).Nonempty}) :=
    Set.Finite.isClosed_sUnion (hfin.subset fun E hE => hE.1) fun E hE =>
      isClosed_of_mem_irreducibleComponents E hE.1
  rw [← hcompl] at hfincompl
  exact compl_compl (connectedComponent x) ▸ isOpen_compl_iff.mpr hfincompl

/-- A smooth projective complex variety admits an ample invertible sheaf. -/
theorem exists_isAmple_of_smoothProjectiveComplexVariety
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
      IsAmple V.scheme L := by
  letI : V.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩
  have hproj : V.scheme.IsProjectiveOver ℂ :=
    isProjectiveOver_complex V.scheme V.projective
  obtain ⟨L, hL⟩ := AlgebraicGeometry.Scheme.IsProjectiveOver.exists_isAmple ℂ V.scheme
  exact ⟨L, hL⟩

/-- Pulling a marked map back along a morphism of bases, replacing it by an isomorphic marked
map, and taking the fibre Euler degree over a composite point does not change the degree. -/
theorem fiberEulerDegree_markedMapPull_iso
    {S Yt : Scheme.{0}} (sY : Yt ⟶ S) {n : ℕ}
    {A B : Over S} (a : B ⟶ A)
    (X : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op A)))
    (X' : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op B)))
    (e : ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj X ≅ X')
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Yt) (K : Type) [Field K]
    (s : Spec (.of K) ⟶ B.left) :
    fiberEulerDegree X'.of.obj.curve.toBase (X'.of.obj.map ≫ pullback.fst sY B.hom) H K s =
      fiberEulerDegree X.of.obj.curve.toBase (X.of.obj.map ≫ pullback.fst sY A.hom) H K
        (s ≫ a.left) := by
  classical
  let Xp := ((markedMapSlicePseudofunctor sY n).map a.op.toLoc).toFunctor.obj X
  have hcurve : Xp.of.obj.curve.toBase = pullback.snd X.of.obj.curve.toBase a.left := by
    show ((markedMapPull sY n a).obj X).of.obj.curve.toBase = _
    rfl
  have hmap : Xp.of.obj.map ≫ pullback.fst sY B.hom =
      pullback.fst X.of.obj.curve.toBase a.left ≫ X.of.obj.map ≫ pullback.fst sY A.hom := by
    show ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom = _
    exact markedMapPull_map_fst (sY := sY) (n := n) a X
  have hXp_eval : fiberEulerDegree Xp.of.obj.curve.toBase
      (Xp.of.obj.map ≫ pullback.fst sY B.hom) H K s =
      fiberEulerDegree X.of.obj.curve.toBase (X.of.obj.map ≫ pullback.fst sY A.hom) H K
        (s ≫ a.left) := by
    rw [hcurve, hmap]
    exact fiberEulerDegree_pullback X.of.obj.curve.toBase
      (X.of.obj.map ≫ pullback.fst sY A.hom) H K a.left s
  let α : Xp.of.obj.curve.total ⟶ X'.of.obj.curve.total :=
    e.hom.iso.hom.hom.curve.hom
  have hαiso : IsIso α := by
    refine ⟨⟨e.hom.iso.inv.hom.curve.hom, ?_, ?_⟩⟩
    · have h := congrArg (fun φ : Xp.of ⟶ Xp.of => φ.hom.curve.hom)
        (Iso.hom_inv_id e.hom.iso)
      simp only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
        PointedPrestableFamily.id_hom] at h
      exact h
    · have h := congrArg (fun φ : X'.of ⟶ X'.of => φ.hom.curve.hom)
        (Iso.inv_hom_id e.hom.iso)
      simp only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
        PointedPrestableFamily.id_hom] at h
      exact h
  haveI : IsIso α := hαiso
  have hbase : α ≫ X'.of.obj.curve.toBase = Xp.of.obj.curve.toBase :=
    e.hom.iso.hom.hom.curve.hom_comp_toBase
  have hmape : α ≫ (X'.of.obj.map ≫ pullback.fst sY B.hom) =
      Xp.of.obj.map ≫ pullback.fst sY B.hom := by
    rw [← Category.assoc, e.hom.iso.hom.hom.hom_comp_map]
  let eIso : X'.of.obj.curve.total ≅ Xp.of.obj.curve.total := (asIso α).symm
  have hbase' : eIso.hom ≫ Xp.of.obj.curve.toBase = X'.of.obj.curve.toBase := by
    calc
      eIso.hom ≫ Xp.of.obj.curve.toBase
          = eIso.hom ≫ (α ≫ X'.of.obj.curve.toBase) := by rw [hbase]
      _ = (eIso.hom ≫ α) ≫ X'.of.obj.curve.toBase := by rw [Category.assoc]
      _ = X'.of.obj.curve.toBase := by
        have hid : eIso.hom ≫ α = 𝟙 X'.of.obj.curve.total := by
          change (asIso α).inv ≫ α = 𝟙 _
          exact (asIso α).inv_hom_id
        rw [hid, Category.id_comp]
  have hmap' : eIso.hom ≫ (Xp.of.obj.map ≫ pullback.fst sY B.hom) =
      X'.of.obj.map ≫ pullback.fst sY B.hom := by
    calc
      eIso.hom ≫ (Xp.of.obj.map ≫ pullback.fst sY B.hom)
          = eIso.hom ≫ (α ≫ (X'.of.obj.map ≫ pullback.fst sY B.hom)) := by rw [hmape]
      _ = (eIso.hom ≫ α) ≫ (X'.of.obj.map ≫ pullback.fst sY B.hom) := by
        rw [Category.assoc]
      _ = X'.of.obj.map ≫ pullback.fst sY B.hom := by
        have hid : eIso.hom ≫ α = 𝟙 X'.of.obj.curve.total := by
          change (asIso α).inv ≫ α = 𝟙 _
          exact (asIso α).inv_hom_id
        rw [hid, Category.id_comp]
  have hiso := fiberEulerDegree_of_iso_total (e := eIso)
    (p := Xp.of.obj.curve.toBase)
    (g := Xp.of.obj.map ≫ pullback.fst sY B.hom) H K s
  have hiso' : fiberEulerDegree X'.of.obj.curve.toBase
      (X'.of.obj.map ≫ pullback.fst sY B.hom) H K s =
      fiberEulerDegree Xp.of.obj.curve.toBase
        (Xp.of.obj.map ≫ pullback.fst sY B.hom) H K s := by
    simpa [hbase', hmap'] using hiso
  exact hiso'.trans hXp_eval

/-- The fibre Euler degree of the base change of a marked map equals the fibre Euler
degree of the original map over the inducing point. -/
theorem fiberEulerDegree_prestablePullback_eq
    {S0 Yt : Scheme.{0}} (sY : Yt ⟶ S0) {n : ℕ}
    (S : Over S0) (ξ : MarkedMapObject sY S.hom n)
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Yt) (K : Type) [Field K]
    (s : Spec (.of K) ⟶ S.left) :
    fiberEulerDegree (ξ.of.obj.pullback s).curve.toBase
        ((ξ.of.obj.pullback s).map ≫
          pullback.fst (pullback.snd sY S.hom) s ≫ pullback.fst sY S.hom) H K
        (𝟙 (Spec (.of K)))
      = fiberEulerDegree ξ.of.obj.curve.toBase
          (ξ.of.obj.map ≫ pullback.fst sY S.hom) H K s := by
  classical
  let q := pullback.snd sY S.hom
  let x := ξ.of.obj.pullback s
  have hmap : x.map ≫ pullback.fst q s =
      pullback.fst ξ.of.obj.curve.toBase s ≫ ξ.of.obj.map :=
    PrestableMap.pullback_map_fst (F := ξ.of.obj) s
  have hmor : (x.map ≫ pullback.fst q s ≫ pullback.fst sY S.hom) =
      (pullback.fst ξ.of.obj.curve.toBase s ≫ ξ.of.obj.map ≫
        pullback.fst sY S.hom) :=
    congrArg (fun m => m ≫ pullback.fst sY S.hom) hmap
  have h1 : fiberEulerDegree x.curve.toBase
      (x.map ≫ pullback.fst q s ≫ pullback.fst sY S.hom) H K (𝟙 (Spec (.of K)))
      = ((InvertibleSheaf.pullback
          (x.map ≫ pullback.fst q s ≫ pullback.fst sY S.hom)).obj H).eulerDegree K :=
    fiberEulerDegree_identity (Over.mk x.curve.toBase)
      (x.map ≫ pullback.fst q s ≫ pullback.fst sY S.hom) H
  letI : (pullback ξ.of.obj.curve.toBase s).Over (Spec (.of K)) :=
    ⟨pullback.snd ξ.of.obj.curve.toBase s⟩
  have h2 : ((InvertibleSheaf.pullback
        (x.map ≫ pullback.fst q s ≫ pullback.fst sY S.hom)).obj H).eulerDegree K
      = ((InvertibleSheaf.pullback
          (pullback.fst ξ.of.obj.curve.toBase s ≫ ξ.of.obj.map ≫
            pullback.fst sY S.hom)).obj H).eulerDegree K := by
    rw [hmor]
    rfl
  have h3 : ((InvertibleSheaf.pullback
        (pullback.fst ξ.of.obj.curve.toBase s ≫ ξ.of.obj.map ≫
          pullback.fst sY S.hom)).obj H).eulerDegree K
      = fiberEulerDegree ξ.of.obj.curve.toBase
          (ξ.of.obj.map ≫ pullback.fst sY S.hom) H K s :=
    (fiberEulerDegree_def (p := ξ.of.obj.curve.toBase)
      (toY := ξ.of.obj.map ≫ pullback.fst sY S.hom) (H := H) (K := K) (a := s)).symm
  exact h1.trans (h2.trans h3)

/-- The image cycle of a marked map over a complex point is the sum of the image cycles of the
projective-line maps of any normalization factorization. -/
theorem markedMapPointImageCycle_eq_sum_imageCycle
    (Y : Over (Spec (.of ℂ))) {n : ℕ}
    (ξ : MarkedMapObject Y.hom (𝟙 (Spec (.of ℂ))) n)
    {V : Type} [Fintype V]
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) ⟶ Y))
    (h : stableMapPointNormalizedFactorization ℂ Y n ξ V g) :
    markedMapPointImageCycle Y.hom ξ = ∑ v : V, imageCycle (g v).left := by
  classical
  apply Subtype.ext
  ext y
  let f := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))
  let I {X : Scheme.{0}} (m : X ⟶ Y.left) : Set X :=
    {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧
      Order.height x = 1 ∧ Order.height (m x) = 1}
  have hfinite (v : V) : (I (g v).left).Finite := by
    have hc : {x : (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left |
        closure {x} ∈ irreducibleComponents
          (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).left}.Finite :=
      Set.Finite.preimage (fun x _ z _ h => (inseparable_iff_closure_eq.mpr h).eq)
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    exact hc.subset (fun x hx => hx.2.1)
  let (v : V) : Fintype (I (g v).left) := (hfinite v).fintype
  let ev : oneCycleGroup Y.left →+ ℤ :=
    { toFun := fun z => z.1 y
      map_zero' := by simp
      map_add' := by intro z w; simp }
  change ev (markedMapPointImageCycle Y.hom ξ) = ev (∑ v : V, imageCycle (g v).left)
  rw [map_sum]
  change (markedMapPointImageCycle Y.hom ξ).1 y = ∑ v : V, (imageCycle (g v).left).1 y
  calc
    _ = ∑ᶠ x : I f, (f.residueDegree x : ℤ) :=
      (markedMapPointImageCycle_apply Y.hom ξ y).trans
        (finsum_set_coe_eq_finsum_mem (f := fun x => (f.residueDegree x : ℤ)) (I f)).symm
    _ = ∑ᶠ q : Σ v, I (g v).left, ((g q.1).left.residueDegree q.2 : ℤ) := by
      by_cases hy : Order.height y = 1
      · let J {X : Scheme.{0}} (m : X ⟶ Y.left) : Set X :=
          {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧ Order.height x = 1}
        have hI : @I = @J := by
          funext X m
          ext x
          exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
            fun h => ⟨h.1, h.2.1, h.2.2, h.1.symm ▸ hy⟩⟩
        rw [hI]
        obtain ⟨e, he⟩ := normalizedComponent_residueBijection ℂ Y ξ g h y
        exact finsum_eq_of_bijective e e.bijective (fun x => congrArg NatCast.natCast (he x))
      · have empty {X : Scheme.{0}} (m : X ⟶ Y.left) : IsEmpty (I m) :=
          ⟨fun x => hy (x.property.1 ▸ x.property.2.2.2)⟩
        let := empty f
        let (v : V) := empty (g v).left
        rw [finsum_of_isEmpty, finsum_of_isEmpty]
    _ = ∑ v : V, ∑ x : I (g v).left, ((g v).left.residueDegree x : ℤ) := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    _ = _ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      calc
        _ = ∑ᶠ x : I (g v).left, ((g v).left.residueDegree x : ℤ) :=
          (finsum_eq_sum_of_fintype _).symm
        _ = _ :=
          (finsum_set_coe_eq_finsum_mem
            (f := fun x => ((g v).left.residueDegree x : ℤ)) (I (g v).left)).trans
              (imageCycle_apply (g v).left y).symm

/-- The stable-map homology class of a finite family of maps is the sum of the single-map
classes. -/
theorem stableMapHomologyClass_eq_sum_units
    (Y : Over (Spec (CommRingCat.of ℂ))) (V : Type) [Fintype V]
    (u : V → ContinuousMap
      (TopCat.of (ComplexPoint
        (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))))
      (TopCat.of (ComplexPoint Y))) :
    stableMapHomologyClass Y V u =
      ∑ v : V, stableMapHomologyClass Y Unit (fun _ => u v) := by
  classical
  let B := Spec (CommRingCat.of ℂ)
  let P : Over B := Over.mk (ProjectiveSpace.toBase (Fin 2) B)
  letI : SmoothOfRelativeDimension 1 P.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := HodgeAtoms.projective_line_connected
  let hfund := HodgeAtoms.integral_complex_fundamental_class 1 P
  let c0 := Classical.choose hfund
  have hc0 := (Classical.choose_spec hfund).1
  obtain ⟨c, hc, hV⟩ :=
    HodgeAtoms.stableMapHomologyClass_exists_fundamental Y V u
  have hcc : c = c0 := hfund.unique hc hc0
  rw [hcc] at hV
  rw [hV]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨c', hc', hUi⟩ :=
    HodgeAtoms.stableMapHomologyClass_exists_fundamental Y Unit (fun _ => u v)
  have hc'eq : c' = c0 := hfund.unique hc' hc0
  rw [hUi, hc'eq]
  simp

/-- If the image cycle of a marked map over the complex point has zero degree against an ample
line bundle, then its integral fibre homology class vanishes. -/
theorem markedMapFibreDegree_eq_zero_of_oneCyclePairing_markedMapPointImageCycle_eq_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (ξ : MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n)
    (h : oneCyclePairing Y.structureMap A
      (markedMapPointImageCycle Y.structureMap ξ) = 0) :
    markedMapFibreDegree Y.scheme Y.structureMap n ξ = 0 := by
  classical
  obtain ⟨W, hW, g, hfac⟩ :=
    stableMapPoint_normalizedConstruction ℂ (Over.mk Y.structureMap) ξ
  letI : Fintype W := hW
  have hcycle := markedMapPointImageCycle_eq_sum_imageCycle (Over.mk Y.structureMap)
    ξ g hfac
  have hsum : ∑ v : W,
      oneCyclePairing Y.structureMap A (imageCycle (g v).left) = 0 := by
    rw [← map_sum]
    rw [← hcycle]
    exact h
  have hnonneg : ∀ v : W,
      0 ≤ oneCyclePairing Y.structureMap A (imageCycle (g v).left) :=
    fun v => (rationalCurveDegreeDichotomy Y A hA (g v)).1
  have hzero : ∀ v : W,
      oneCyclePairing Y.structureMap A (imageCycle (g v).left) = 0 :=
    fun v => (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun v _ => hnonneg v)).1 hsum v (Finset.mem_univ v)
  have hhomzero : ∀ v : W,
      stableMapHomologyClass (Over.mk Y.structureMap) Unit
        (fun _ => Point.continuousMap (g v)) = 0 :=
    fun v => (rationalCurveDegreeDichotomy Y A hA (g v)).2 (hzero v)
  have hclass : stableMapHomologyClass (Over.mk Y.structureMap) W
      (fun v => Point.continuousMap (g v)) = 0 := by
    rw [stableMapHomologyClass_eq_sum_units]
    exact Finset.sum_eq_zero (fun v _ => hhomzero v)
  have hdeg := normalizedComponents_fibreDegree (Over.mk Y.structureMap) ξ g hfac
  exact hdeg.symm.trans hclass

/-- A nonzero homological degree class forces the map of an `n`-marked stable map family to be
nonconstant on every geometric fibre: a constant map has degree zero. -/
@[blueprint "qstab2_part1_basic_geometry_nonconstant"]
theorem qstab2Part1BasicGeometryNonconstant
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hβ0 : β ≠ 0)
    (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left) :
    ¬ (Set.range ((ξ.obj.of.obj.pullback s).map)).Subsingleton := by
  intro hconst
  -- The K-point of `S` gives a ℂ-scheme structure on `Spec K` and a morphism over ℂ.
  letI : Algebra ℂ K :=
    (Stacks.AlgebraicGeometry.ringHomOfSpec (s ≫ S.hom)).toAlgebra
  set SK : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) with hSK_def
  have halg : algebraMap ℂ K =
      Stacks.AlgebraicGeometry.ringHomOfSpec (s ≫ S.hom) :=
    RingHom.algebraMap_toAlgebra (Stacks.AlgebraicGeometry.ringHomOfSpec (s ≫ S.hom))
  have hSK : SK.hom = s ≫ S.hom := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = s ≫ S.hom
    rw [halg]
    exact Stacks.AlgebraicGeometry.Spec_map_ringHomOfSpec (s ≫ S.hom)
  let gK : SK ⟶ S := Over.homMk s hSK.symm
  set ξK : (HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op SK)) :=
    ((HodgeAtoms.Stack.markedMapSlicePseudofunctor V.structureMap n).map
      gK.op.toLoc).toFunctor.obj ξ.obj with hξK_def
  -- A finite-type model of the pullback to `Spec K`.
  have : IsIntegral V.scheme := inferInstance
  have : IsGrothendieckProjective V.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  obtain ⟨m⟩ := Stack.exists_finite_type_model ℂ V.scheme V.structureMap n K ξK
  -- The model's degree-β locus is all of `m.T`.
  have hloc : m.phi.left.base ⁻¹'
      Stack.markedMapDegreeLocus V.scheme V.structureMap n m.T m.finiteType.1 m.eta β = Set.univ :=
    hβ SK gK m
  -- Every point of `SK` lands in the degree-β locus of the model.
  have hmem (x : SK.left) :
      m.phi.left x ∈
        Stack.markedMapDegreeLocus V.scheme V.structureMap n m.T m.finiteType.1 m.eta β := by
    simpa only [Set.mem_preimage, Set.mem_univ] using
      Set.eq_univ_iff_forall.mp hloc x
  -- On the connected component through `m.phi x`, every complex point has complex fiber
  -- class `β`.
  have hcomp (x : SK.left) (z : ComplexPoint m.T)
      (hz : z.underlying ∈ connectedComponent (m.phi.left x)) :
      complexFiberClass (Over.mk V.structureMap) m.T n m.eta z = β := by
    obtain ⟨Z, ⟨t₀, rfl⟩, hxZ, hZ⟩ :=
      (Stack.mem_markedMapDegreeLocus_iff V.scheme V.structureMap n m.T m.finiteType.1 m.eta β
        (m.phi.left x)).mp (hmem x)
    have hZeq : connectedComponent t₀ = connectedComponent (m.phi.left x) :=
      (connectedComponent_eq_iff_mem.mpr hxZ).symm
    have hzZ : z.underlying ∈ connectedComponent t₀ := by
      rw [hZeq]; exact hz
    have hdeg := hZ z hzZ
    rw [complexFiberClass_eq_markedMapFibreDegree]
    exact hdeg
  -- Closed point of `Spec K` and its image in the model base.
  let x0 : SK.left := IsLocalRing.closedPoint K
  let t : m.T.left := m.phi.left x0
  haveI : LocallyOfFiniteType m.T.hom := m.finiteType.1
  haveI : QuasiCompact m.T.hom := m.finiteType.2
  haveI : IsNoetherian m.T.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian m.T.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace m.T.hom }
  have hZopen : IsOpen (connectedComponent t) :=
    connectedComponent_isOpen_of_noetherianSpace t
  let Z : m.T.left.Opens := ⟨connectedComponent t, hZopen⟩
  have hZne : (Z : Set m.T.left).Nonempty := ⟨t, mem_connectedComponent⟩
  obtain ⟨c, hcZ⟩ :=
    Stacks.Groupoids.exists_comp_mem_of_nonempty (k := ℂ) Z hZne
  let zc : ComplexPoint m.T := Over.homMk c.left (by
    have h := Over.w c
    rwa [Over.tensorUnit_hom] at h)
  have hunder : zc.underlying = zc.left (IsLocalRing.closedPoint ℂ) := by
    simpa [AlgebraicGeometry.Point.underlying, AlgebraicGeometry.Point.stalkData] using
      AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst m.T.left (CommRingCat.of ℂ) zc.left
  have hcZ' : zc.underlying ∈ connectedComponent t := by
    rw [hunder]
    exact hcZ
  have hcompc : complexFiberClass (Over.mk V.structureMap) m.T n m.eta zc = β :=
    hcomp x0 zc hcZ'
  -- Choose an ample line bundle on `V`.
  obtain ⟨H, hH⟩ := exists_isAmple_of_smoothProjectiveComplexVariety V
  let Ccurve : PointedPrestableFamily m.T.left n := m.eta.of.obj.curve
  let gV : Ccurve.total ⟶ V.scheme :=
    m.eta.of.obj.map ≫ pullback.fst V.structureMap m.T.hom
  obtain ⟨δ, hδloc, hδ⟩ := fiberEulerDegree_locallyConstant Ccurve gV H
  let q := pullback.snd V.structureMap S.hom
  let x := ξ.obj.of.obj.pullback s
  -- The `K`-fibre Euler degree of the model equals that of the given family at `s`.
  have hm_eta_eq : fiberEulerDegree Ccurve.toBase gV H K (m.phi.left) =
      fiberEulerDegree ξ.obj.of.obj.curve.toBase
        (ξ.obj.of.obj.map ≫ pullback.fst V.structureMap S.hom) H K s := by
    have hA1 := fiberEulerDegree_markedMapPull_iso (sY := V.structureMap) (n := n)
      (a := m.phi) (X := m.eta) (X' := ξK) m.theta H K
      (𝟙 (Spec (.of K)))
    have hA2 := fiberEulerDegree_markedMapPull_iso (sY := V.structureMap) (n := n)
      (a := gK) (X := ξ.obj) (X' := ξK) (Iso.refl ξK) H K
      (𝟙 (Spec (.of K)))
    have hA1' : fiberEulerDegree ξK.of.obj.curve.toBase
        (ξK.of.obj.map ≫ pullback.fst V.structureMap
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))) H K
        (𝟙 (Spec (.of K))) =
        fiberEulerDegree Ccurve.toBase gV H K (m.phi.left) := by
      simpa [Ccurve, gV] using hA1
    have hA2' : fiberEulerDegree ξK.of.obj.curve.toBase
        (ξK.of.obj.map ≫ pullback.fst V.structureMap SK.hom) H K
        (𝟙 (Spec (.of K))) =
        fiberEulerDegree ξ.obj.of.obj.curve.toBase
          (ξ.obj.of.obj.map ≫ pullback.fst V.structureMap S.hom) H K s := by
      simpa [gK] using hA2
    exact hA1'.symm.trans hA2'
  have hpre := fiberEulerDegree_prestablePullback_eq (sY := V.structureMap) (n := n)
    S ξ.obj H K s
  -- The map of the `K`-fibre family is constant, so its Euler degree is zero.
  have hxzero : fiberEulerDegree x.curve.toBase
      (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom) H K
      (𝟙 (Spec (.of K))) = 0 := by
    haveI : Subsingleton (Spec (.of K)) := inferInstance
    haveI : Nonempty (Spec (.of K)) := ⟨IsLocalRing.closedPoint K⟩
    haveI : ConnectedSpace x.curve.total :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := x.curve.toBase)
    haveI : Nonempty x.curve.total := inferInstance
    haveI : LocallyOfFiniteType x.curve.toBase := inferInstance
    haveI : JacobsonSpace (Spec (.of K)) := inferInstance
    haveI : JacobsonSpace x.curve.total :=
      LocallyOfFiniteType.jacobsonSpace x.curve.toBase
    let z0 : x.curve.total := Classical.arbitrary _
    obtain ⟨xclo, -, hxclo⟩ := AlgebraicGeometry.exists_closedPoint_specializes z0
    let Q := pullback q s
    let iQ : Q ⟶ Spec (.of K) := pullback.snd q s
    haveI : Q.Over (Spec (.of K)) := ⟨iQ⟩
    haveI : IsProper q := inferInstance
    haveI : IsProper iQ := inferInstance
    haveI : IsSeparated iQ := (inferInstance : IsProper iQ).toIsSeparated
    haveI : LocallyOfFiniteType iQ := inferInstance
    haveI : JacobsonSpace Q := LocallyOfFiniteType.jacobsonSpace iQ
    letI : x.curve.total.Over (Spec (.of K)) :=
      OverClass.fromOver (Over.mk x.curve.toBase)
    haveI : IsReduced x.curve.total :=
      isReduced_total_of_prestableFamily x.curve.toBase
    haveI : LocallyOfFiniteType x.map := inferInstance
    have hpmem : x.map xclo ∈ closedPoints Q :=
      Scheme.Hom.closedPoints_subset_preimage_closedPoints x.map
        (by rw [mem_closedPoints_iff]; exact hxclo)
    have hpclosed : IsClosed ({x.map xclo} : Set Q) := mem_closedPoints_iff.mp hpmem
    have hconst_map : ∀ z : x.curve.total, x.map z = x.map xclo := by
      intro z
      exact hconst (Set.mem_range_self z) (Set.mem_range_self xclo)
    let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Q :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.fst q s ≫ pullback.fst V.structureMap S.hom)).obj H
    have hzero_pull : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback x.map).obj L).eulerDegree K = 0 :=
      eulerDegree_pullback_eq_zero_of_constant (k := K) x.curve.toBase iQ x.map x.w
        (x.map xclo) hpclosed hconst_map L
    have hclass :
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom)).obj H) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback x.map).obj L) := by
      calc
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom)).obj H)
            = TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom)
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk H) :=
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ H).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback x.map
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                (pullback.fst q s ≫ pullback.fst V.structureMap S.hom)
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)) :=
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp _ _ _).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback x.map
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by
          rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback x.map).obj L) :=
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ L
    have hzero_target :
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom)).obj H).eulerDegree K = 0 := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk K, hclass,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk K]
      exact hzero_pull
    have hid := fiberEulerDegree_identity (Over.mk x.curve.toBase)
      (x.map ≫ pullback.fst q s ≫ pullback.fst V.structureMap S.hom) H
    simp only [Over.mk_hom] at hid
    exact hid.trans hzero_target
  have hδK : fiberEulerDegree Ccurve.toBase gV H K (m.phi.left) = 0 := by
    rw [hm_eta_eq, ← hpre]
    exact hxzero
  have hδt : δ t = 0 := (hδ K m.phi.left x0).symm.trans hδK
  -- At the complex point `c` in the connected component of `t`, the fibre class is `β`.
  let ηc : MarkedMapObject V.structureMap (𝟙 (Spec (.of ℂ))) n :=
    ((markedMapSlicePseudofunctor V.structureMap n).map zc.op.toLoc).toFunctor.obj m.eta
  have hdegη : markedMapFibreDegree V.scheme V.structureMap n ηc = β := by
    rw [← complexFiberClass_eq_markedMapFibreDegree V.scheme V.structureMap m.T n m.eta zc]
    exact hcompc
  have hAc := fiberEulerDegree_markedMapPull_iso (sY := V.structureMap) (n := n)
    (a := zc) (X := m.eta) (X' := ηc) (Iso.refl ηc) H ℂ (𝟙 (Spec (.of ℂ)))
  have hpointc := markedMapPoint_fiberEulerDegree_eq_oneCyclePairing
    (Over.mk V.structureMap) ηc H
  have hpairocalc : fiberEulerDegree Ccurve.toBase gV H ℂ zc.left =
      oneCyclePairing V.structureMap H
        (markedMapPointImageCycle V.structureMap ηc) := by
    have hAc' : fiberEulerDegree ηc.of.obj.curve.toBase
        (ηc.of.obj.map ≫ pullback.fst V.structureMap (Over.mk (𝟙 (Spec (.of ℂ)))).hom) H ℂ
        (𝟙 (Spec (.of ℂ))) =
        fiberEulerDegree Ccurve.toBase gV H ℂ zc.left := by
      simpa [Ccurve, gV] using hAc
    exact hAc'.symm.trans hpointc
  have hδc_formula := hδ ℂ zc.left (IsLocalRing.closedPoint ℂ)
  have hδeq : δ zc.underlying = δ t :=
    hδloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hcZ'
      mem_connectedComponent
  have hEc0 : fiberEulerDegree Ccurve.toBase gV H ℂ zc.left = 0 := by
    calc
      fiberEulerDegree Ccurve.toBase gV H ℂ zc.left
          = δ (zc.left (IsLocalRing.closedPoint ℂ)) := hδc_formula
      _ = δ zc.underlying := (congrArg δ hunder).symm
      _ = δ t := hδeq
      _ = 0 := hδt
  have hpair0 : oneCyclePairing V.structureMap H
      (markedMapPointImageCycle V.structureMap ηc) = 0 :=
    hpairocalc.symm.trans hEc0
  have hdegzero : markedMapFibreDegree V.scheme V.structureMap n ηc = 0 :=
    markedMapFibreDegree_eq_zero_of_oneCyclePairing_markedMapPointImageCycle_eq_zero
      V n H hH ηc hpair0
  exact hβ0 (hdegη.symm.trans hdegzero)

end HodgeAtoms
