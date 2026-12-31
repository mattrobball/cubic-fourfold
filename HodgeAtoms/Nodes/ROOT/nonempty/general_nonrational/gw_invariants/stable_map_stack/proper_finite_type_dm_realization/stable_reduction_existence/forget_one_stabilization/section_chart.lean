module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Chart
public import StacksFrontier.AlgebraicGeometry.Constructions.GradedSectionRingMap
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
import StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.Basic
import StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.Annihilator
import StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.RatioCompactCover
import StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjRatios
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjUniversal
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveEmbedding
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.nonvanishing_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_pencil_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_ring_pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DirectSum
open MonoidalCategory
open TauCeti.AlgebraicGeometry
open Stacks.GradedSections Stacks.TensorPowers Stacks.AmpleFiniteAvoidance
open Stacks.AlgebraicGeometry.ProjChartFromRatios
open Stacks.AlgebraicGeometry.GradedSectionRingMap
open scoped TensorProduct

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- On a quasi-compact quasi-separated scheme covered by the nonvanishing opens of finitely many
degree one sections, every chart ring of the section ring at one of them is the ring of functions
on its nonvanishing open. -/
theorem chartRingMap_bijective_of_cover {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] {r : ℕ} (a : Fin r → powSections L 1)
    (hcover : (⊤ : X.Opens) ≤ ⨆ i, nvOpen L (a i)) (i : Fin r) :
    Function.Bijective (Stacks.SectionRingChartMap.chartRingMap L (a i)
      (le_refl (nvOpen L (a i)))) := by
  have hcpt : ∀ j, IsCompact ((nvOpen L (a j) : X.Opens) : Set X) := fun j =>
    Stacks.NonvanishingAffineIntersection.isCompact_nonvanishingOpen
      (natTensorPow L 1) (Stacks.SectionProduct.globalSection X _ (a j))
  -- a finite affine cover, each open inside one of the nonvanishing opens
  have haff : ∀ x : X, ∃ (j : Fin r) (V : X.Opens), IsAffineOpen V ∧ x ∈ V ∧
      V ≤ nvOpen L (a j) := by
    intro x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hcover (Opens.mem_top x))
    obtain ⟨V, hV, hxV, hVj⟩ := exists_isAffineOpen_mem_and_subset hj
    exact ⟨j, V, hV, hxV, hVj⟩
  choose j V hVaff hxV hVj using haff
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  have hTcover : (⊤ : X.Opens) ≤ ⨆ t : T, V t.1 := by
    intro x _
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨t, ht⟩, hxt⟩
  have hker : ∀ (n : ℕ) (z : sectionRing L), z ∈ grading L (n * 1) →
      Stacks.SectionRingChartMap.chartFamily L (a i) (le_refl (nvOpen L (a i))) n z = 0 →
      ∃ k : ℕ, DirectSum.of (powSections L) 1 (a i) ^ k * z = 0 := by
    intro n z hz h0
    obtain ⟨t, ht⟩ := Stacks.SectionRingChartBijective.exists_shift_numerator L (a i) n hz
    have hnum : Stacks.SectionRingChartMap.numMap L (a i) (le_refl (nvOpen L (a i))) (n + 1)
        (Nat.le_add_left 1 n) (Stacks.SectionProduct.globalSection X _ t) = 0 := by
      rw [← Stacks.SectionRingChartMap.chartFamily_eq_numMap L (a i)
        (le_refl (nvOpen L (a i))) n z t ht]
      exact h0
    have hres : Stacks.SectionExtension.resTop (nvOpen L (a i))
        (Stacks.SectionProduct.globalSection X _ t) = 0 := by
      have h := Stacks.SectionRingChartMap.numMap_smul_resTop L (a i)
        (le_refl (nvOpen L (a i))) (n + 1) (Nat.le_add_left 1 n)
        (Stacks.SectionProduct.globalSection X _ t)
      rw [hnum, zero_smul] at h
      exact h.symm
    obtain ⟨k, hk⟩ := Stacks.SectionRingChartBijective.exists_pow_mul_of_eq_zero_of_cover L
      (a i) (ι := T) (fun t => a (j t.1)) _ rfl (fun t => V t.1) (fun t => hVj t.1)
      (fun t => hVaff t.1) hTcover t hres
    refine ⟨k + 1, ?_⟩
    have hcalc : DirectSum.of (powSections L) 1 (a i) ^ (k + 1) * z =
        DirectSum.of (powSections L) (1 * (n + 1)) t *
          DirectSum.of (powSections L) 1 (a i) ^ k := by
      rw [ht]; ring
    rw [hcalc, hk]
  have hsurj : ∀ y : Γ(X, nvOpen L (a i)), ∃ (n : ℕ) (z : sectionRing L),
      z ∈ grading L (n * 1) ∧
        Stacks.SectionRingChartMap.chartFamily L (a i) (le_refl (nvOpen L (a i))) n z = y := by
    intro y
    have hqs : ∀ U : X.Opens, IsQuasiSeparated (U : Set X) := fun U =>
      (isQuasiSeparated_univ_iff.2 inferInstance).of_subset (Set.subset_univ _)
    obtain ⟨m, hm, t, ht⟩ := Stacks.SectionRingChartBijective.exists_ratio_powSec_of_compact_cover
      L (a i) (ι := ULift.{u} (Fin r)) (fun k => a k.down) _ rfl (fun k => nvOpen L (a k.down))
      (fun _ => rfl) (fun k => hcpt k.down) (fun k => hqs _)
      (fun k l => QuasiSeparatedSpace.inter_isCompact _ _ (nvOpen L (a k.down)).isOpen
        (hcpt k.down) (nvOpen L (a l.down)).isOpen (hcpt l.down))
      (fun x hx => by
        obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hcover hx)
        exact Opens.mem_iSup.2 ⟨⟨k⟩, hk⟩) y
    have hb : nvOpen L (a i) ≤ nvOpen L (Stacks.SectionExtension.powSec L (a i) m) :=
      Stacks.SectionRingChartMap.le_nvOpen_powSec L (a i) le_rfl m hm
    have hratio : Stacks.SectionRingChartMap.ratio L (Stacks.SectionExtension.powSec L (a i) m)
        hb t = y :=
      Stacks.SectionRingChartMap.ratio_unique L _ hb t y ht
    have hz1 : DirectSum.of (powSections L) (1 * m) t ∈ grading L (1 * m) :=
      Stacks.ExternalGrading.of_mem_summand _ _
    have hz2 : DirectSum.of (powSections L) (1 * m) t ∈ grading L (m * 1) := by
      rw [Nat.mul_comm m 1]
      exact hz1
    refine ⟨m, DirectSum.of (powSections L) (1 * m) t, hz2, ?_⟩
    calc Stacks.SectionRingChartMap.chartFamily L (a i) (le_refl (nvOpen L (a i))) m
          (DirectSum.of (powSections L) (1 * m) t)
        = Stacks.SectionRingChartMap.numMapR L (a i) (le_refl (nvOpen L (a i))) (m + 1)
            (Nat.le_add_left 1 m) (DirectSum.of (powSections L) 1 (a i) *
              DirectSum.of (powSections L) (1 * m) t) := rfl
      _ = Stacks.SectionRingChartMap.numMapR L (a i) (le_refl (nvOpen L (a i))) m hm
            (DirectSum.of (powSections L) (1 * m) t) :=
          Stacks.SectionRingChartMap.numMapR_of_mul L (a i) (le_refl (nvOpen L (a i))) m hm
            (Nat.le_add_left 1 m) hz1
      _ = y := by
          rw [Stacks.SectionRingChartMap.numMapR_def,
            Stacks.SectionRingChartMap.ratioR_of]
          exact hratio
  exact ⟨Stacks.SheafOfModules.homogeneousLocalizationLiftOfDegree_injective (grading L)
      (Stacks.ExternalGrading.of_mem_summand 1 (a i))
      (Stacks.SectionRingChartMap.chartFamily L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_pow_mul L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_one L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_mul L (a i) (le_refl (nvOpen L (a i)))) hker,
    Stacks.SheafOfModules.homogeneousLocalizationLiftOfDegree_surjective (grading L)
      (Stacks.ExternalGrading.of_mem_summand 1 (a i))
      (Stacks.SectionRingChartMap.chartFamily L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_pow_mul L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_one L (a i) (le_refl (nvOpen L (a i))))
      (Stacks.SectionRingChartMap.chartFamily_mul L (a i) (le_refl (nvOpen L (a i)))) hsurj⟩

/-- On a genus zero prestable family over an affine base, global sections generating the sections
of a line bundle of nonnegative degree on every component have no common zero. -/
theorem genusZero_iSup_nonvanishingLocus_eq_top {C : Scheme.{u}} {R : Type u} [CommRing R]
    (π : C ⟶ Spec (.of R)) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (L : InvertibleSheaf C)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    {r : ℕ} (t : Fin r → Γ(L.obj, ⊤)) :
    letI : Module R Γ(L.obj, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom
    Submodule.span R (Set.range t) = ⊤ → ⨆ i, L.obj.nonvanishingLocus (t i) = ⊤ := by
  letI : Module R Γ(L.obj, ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom
  intro hspan
  have : IsProper π := inferInstance
  refine eq_top_iff.2 fun x _ => ?_
  let K := AlgebraicClosure (C.residueField x)
  let h : Spec (.of K) ⟶ C :=
    Spec.map (CommRingCat.ofHom (algebraMap (C.residueField x) K)) ≫ C.fromSpecResidueField x
  letI : Algebra R K := (Spec.preimage (h ≫ π)).hom.toAlgebra
  set s : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K)) with hs
  have hsh : s = h ≫ π := Spec.map_preimage (h ≫ π)
  set g := pullback.fst π s with hg
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let y : ↥(pullback π s) := pullback.lift h (𝟙 _) (by rw [Category.id_comp, hsh]) pt
  have hy : g y = x := by
    have h1 : pullback.lift h (𝟙 _) (by rw [Category.id_comp, hsh]) ≫ g = h :=
      pullback.lift_fst _ _ _
    have h2 := congrArg (fun k : Spec (.of K) ⟶ C => k pt) h1
    refine h2.trans ?_
    exact Scheme.fromSpecResidueField_apply x _
  set L' : InvertibleSheaf (pullback π s) := (InvertibleSheaf.pullback g).obj L with hL'
  have : PrestableFamily (pullback.snd π s) := inferInstance
  have hgK : Stack.GenusZero (pullback.snd π s) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgenus
  letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  have hgen : L'.IsGloballyGenerated := by
    have : PrestableFamily (pullback π s ↘ Spec (.of K)) :=
      inferInstanceAs (PrestableFamily (pullback.snd π s))
    have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction
        (pullback.snd π s)).counit.app L'.obj) :=
      genusZero_nonneg_globallyGenerated (K := K) (X := pullback π s) hgK L' (hnonneg K s)
    exact isGloballyGenerated_of_epi_counit (pullback.snd π s) L'
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (pullback π s)
      ((Scheme.Modules.pullback g).obj L.obj) := L'.property
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ((Scheme.Modules.pullback g).obj L.obj, ⊤),
      y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus σ :=
    InvertibleSheaf.isGloballyGenerated_iff.1 hgen y
  -- the sections of the fibre are spanned by the pulled back generators
  have hacy := Stack.genusZero_acyclic_pushforward π hgenus L hnonneg
  have : L.obj.IsQuasicoherent := inferInstance
  have hbc := exists_linearEquiv_sections_baseChange (K := K) π L.obj (hacy.2 s)
  letI : Module K Γ((Scheme.Modules.pullback g).obj L.obj, ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom
  obtain ⟨e, he⟩ : ∃ e : K ⊗[R] Γ(L.obj, ⊤) ≃ₗ[K]
      Γ((Scheme.Modules.pullback g).obj L.obj, ⊤),
      ∀ (b : K) (u : Γ(L.obj, ⊤)), e (b ⊗ₜ u) =
        b • (show Γ((Scheme.Modules.pullback g).obj L.obj, ⊤) from
          g.pullbackSections L.obj ⊤ u) := hbc
  set p : Fin r → Γ((Scheme.Modules.pullback g).obj L.obj, ⊤) := fun i =>
    g.pullbackSections L.obj ⊤ (t i) with hp
  have hmem : ∀ z : K ⊗[R] Γ(L.obj, ⊤), e z ∈ Submodule.span K (Set.range p) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    | tmul b u =>
      have hu : u ∈ Submodule.span R (Set.range t) := hspan ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 hu
      rw [← hc, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K (c i), map_smul, he]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hσ' : σ ∈ Submodule.span K (Set.range p) := by
    have := hmem (e.symm σ)
    rwa [e.apply_symm_apply] at this
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun K |>.1 hσ'
  letI : Stacks.Ample.IsInvertibleModule (pullback π s)
      ((Scheme.Modules.pullback g).obj L.obj) := invertibleSheaf_isInvertibleModule L'
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj := L.property
  have hy2 : y ∈ Stacks.ProjectiveFromSections.nvOpen
      ((Scheme.Modules.pullback g).obj L.obj) σ := by
    change y ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ _ _
    rw [nonvanishingOpen_eq_nonvanishingLocus]
    exact hσ
  have hy3 := Stacks.AlgebraicGeometry.nvOpen_sum_smul_le
    ((Scheme.Modules.pullback g).obj L.obj)
    (fun i => ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom (c i)) p
  have hc' : (∑ i, ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd π s).appTop).hom (c i) • p i) =
      σ := hc
  rw [hc'] at hy3
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hy3 hy2)
  change y ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ _ _ at hi
  rw [nonvanishingOpen_eq_nonvanishingLocus] at hi
  have hi' : y ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus (t i) := by
    rw [← Scheme.Hom.nonvanishingLocus_pullbackSections]
    exact hi
  refine Opens.mem_iSup.2 ⟨i, ?_⟩
  rw [← hy]
  exact hi'

/-- On a genus zero prestable family over an affine base, degree one elements generating the degree
one part of the section ring of a line bundle of nonnegative degree on every component have
nonvanishing opens covering the curve, and the chart ring of the section ring at each of them is
the ring of functions on its nonvanishing open. -/
theorem genusZero_sectionRing_chart_bijective {C : Scheme.{u}} {R : Type u} [CommRing R]
    (π : C ⟶ Spec (.of R)) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (L : InvertibleSheaf C) [Stacks.Ample.IsInvertibleModule C L.obj]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ Spec (.of R)),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    {r : ℕ} (a : Fin r → powSections L.obj 1) :
    letI : Algebra R (sectionRing L.obj) :=
      ((degreeZeroHom L.obj).comp ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom).toAlgebra
    (∀ u : powSections L.obj 1, DirectSum.of (powSections L.obj) 1 u ∈ Submodule.span R
        (Set.range fun i => DirectSum.of (powSections L.obj) 1 (a i))) →
      (⊤ : C.Opens) ≤ ⨆ i, nvOpen L.obj (a i) ∧
      ∀ i, Function.Bijective (Stacks.SectionRingChartMap.chartRingMap L.obj (a i)
        (le_refl (nvOpen L.obj (a i)))) := by
  set ρ : R →+* Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop).hom with hρ
  letI : Algebra R (sectionRing L.obj) := ((degreeZeroHom L.obj).comp ρ).toAlgebra
  intro hgen
  have : IsProper π := inferInstance
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated π
  let e := Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow L.obj
  let gs : powSections L.obj 1 → Γ(natTensorPow L.obj 1, ⊤) := fun u =>
    Stacks.SectionProduct.globalSection C (natTensorPow L.obj 1) u
  have hsg : ∀ u : powSections L.obj 1, secOf L.obj (gs u) = u := fun u =>
    AddEquiv.symm_apply_apply _ u
  set t : Fin r → Γ(L.obj, ⊤) := fun i => e.hom.app ⊤ (gs (a i)) with ht
  letI : Module R Γ(L.obj, ⊤) := Module.compHom _ ρ
  have hspan : Submodule.span R (Set.range t) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    let u : powSections L.obj 1 := secOf L.obj (e.inv.app ⊤ w)
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun R |>.1 (hgen u)
    have hterm : ∀ i, c i • DirectSum.of (powSections L.obj) 1 (a i) =
        DirectSum.of (powSections L.obj) 1 (secOf L.obj (ρ (c i) • gs (a i))) := by
      intro i
      rw [← degreeZeroHom_mul_of_secOf, hsg, Algebra.smul_def]
      rfl
    let lin : Γ(natTensorPow L.obj 1, ⊤) →+ sectionRing L.obj :=
      (DirectSum.of (powSections L.obj) 1).comp
        (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C
          (natTensorPow L.obj 1)).symm.toAddMonoidHom
    have h1 : lin (∑ i, ρ (c i) • gs (a i)) = lin (e.inv.app ⊤ w) := by
      rw [map_sum]
      exact (Finset.sum_congr rfl fun i _ => (hterm i).symm).trans hc
    have h2 : ∑ i, ρ (c i) • gs (a i) = e.inv.app ⊤ w :=
      (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C
        (natTensorPow L.obj 1)).symm.injective (DirectSum.of_injective (β := powSections L.obj) 1 h1)
    have h3 : w = ∑ i, c i • t i := by
      have h4 := congrArg (fun v => e.hom.app ⊤ v) h2
      simp only [map_sum] at h4
      have h5 : e.hom.app ⊤ (e.inv.app ⊤ w) = w :=
        congrArg (fun k => (Scheme.Modules.Hom.app k ⊤) w) e.inv_hom_id
      rw [h5] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun i _ => Scheme.Modules.Hom.app_smul _ _ _
    rw [h3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcov := genusZero_iSup_nonvanishingLocus_eq_top π hgenus L hnonneg t hspan
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj := L.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (natTensorPow L.obj 1) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C).prop_of_iso e.symm L.property
  have hnv : ∀ i, nvOpen L.obj (a i) = L.obj.nonvanishingLocus (t i) := by
    intro i
    unfold Stacks.AmpleFiniteAvoidance.nvOpen
    rw [nonvanishingOpen_eq_nonvanishingLocus]
    exact (Scheme.Modules.nonvanishingLocus_hom_app e (gs (a i))).symm
  have hcover : (⊤ : C.Opens) ≤ ⨆ i, nvOpen L.obj (a i) := by
    simp only [hnv, hcov, le_refl]
  exact ⟨hcover, fun i => chartRingMap_bijective_of_cover L.obj a hcover i⟩

end HodgeAtoms
