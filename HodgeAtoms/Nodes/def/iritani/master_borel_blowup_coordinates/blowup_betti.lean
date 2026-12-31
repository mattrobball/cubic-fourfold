module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.total_q_bijection_from_degreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank_of_isManifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.Geometry.Manifold.Complex.Analytic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeModuleSectionsNaturality
import StacksFrontier.AlgebraicGeometry.Spaces.ChartHomEquivComponent
import StacksFrontier.Cotangent.NaiveComparisonAgreement

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open scoped AlgebraicGeometry DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Degreewise rational Betti numbers of a blowup: for a smooth projective
integral variety `Y` over `ℂ` with an integral smooth centre of codimension
`r ≥ 2`, the rational finrank in degree `m` of the blowup is the finrank of
`Y` plus the sum over `0 ≤ ℓ ≤ r - 2` of the finranks of the centre in degrees
`m - 2ℓ - 2` (zero when `2ℓ + 2 > m`). Extracted degree by degree from the
total rational blowup decomposition bijection. -/
theorem finrank_singularCohomology_blowup_rat (Y : Over S)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (JJ : Y.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral JJ.subscheme] [Smooth (JJ.subschemeι ≫ Y.hom)]
    (n r' : ℕ) [SmoothOfRelativeDimension n Y.hom]
    [SmoothOfRelativeDimension (n - r') (JJ.subschemeι ≫ Y.hom)]
    (hr' : 2 ≤ r') (hrn : r' ≤ n)
    (hcodimK : topologicalKrullDim Y.left = topologicalKrullDim JJ.subscheme + r')
    (m : ℕ) :
    Module.finrank ℚ (Cohomology ℚ
        (TopCat.of (ComplexPoint (Over.mk (JJ.blowUpπ ≫ Y.hom)))) m) =
      Module.finrank ℚ (Cohomology ℚ (TopCat.of (ComplexPoint Y)) m) +
      ∑ ℓ ∈ Finset.range (r' - 1), (if 2 * ℓ + 2 ≤ m then
        Module.finrank ℚ (Cohomology ℚ
          (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) (m - 2 * ℓ - 2))
        else 0) := by
  classical
  haveI : IsProjective (JJ.subschemeι ≫ Y.hom) :=
    closedSubscheme_isProjective ℂ Y.hom JJ.subschemeι
  have hfinQ : ∀ (W : Over S) [AlgebraicGeometry.IsIntegral W.left] [Smooth W.hom]
      [IsProjective W.hom] (j : ℕ),
      Module.Finite ℚ ((TopCat.of (ComplexPoint W)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j) := by
    intro W _ _ _ j
    have hhom := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ W j
    have hhom' : FiniteDimensional ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of (ComplexPoint W))) := hhom
    haveI : FiniteDimensional ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of (ComplexPoint W))) := hhom'
    exact Module.Finite.equiv
      ((TopCat.of (ComplexPoint W)).singularCohomologyDualEquiv j).symm
  haveI : AlgebraicGeometry.IsIntegral (Over.mk (JJ.subschemeι ≫ Y.hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral JJ.subscheme)
  haveI : Smooth (Over.mk (JJ.subschemeι ≫ Y.hom)).hom :=
    inferInstanceAs (Smooth (JJ.subschemeι ≫ Y.hom))
  haveI : IsProjective (Over.mk (JJ.subschemeι ≫ Y.hom)).hom :=
    inferInstanceAs (IsProjective (JJ.subschemeι ≫ Y.hom))
  have hfinCoh : ∀ (W : Over S) [AlgebraicGeometry.IsIntegral W.left] [Smooth W.hom]
      [IsProjective W.hom] (j : ℕ),
      Module.Finite ℚ (Cohomology ℚ (TopCat.of (ComplexPoint W)) j) := by
    intro W _ _ _ j
    haveI := hfinQ W j
    exact Module.Finite.equiv
      ((cochainModelComparison ℚ (TopCat.of (ComplexPoint W)) j).toLinearEquiv).symm
  haveI hfinY : ∀ j, Module.Finite ℚ (Cohomology ℚ (TopCat.of (ComplexPoint Y)) j) :=
    fun j => hfinCoh Y j
  haveI hfinZ : ∀ j, Module.Finite ℚ (Cohomology ℚ
      (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) j) :=
    fun j => hfinCoh (Over.mk (JJ.subschemeι ≫ Y.hom)) j
  have hBbij : Function.Bijective (blowupDecompositionMap Y.hom n r' JJ hr' hrn) :=
    blowupDecompositionMap_bijective Y.hom n r' JJ hr' hrn hcodimK
  have hdecomp : ∀ (x : ⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k))
      (z : Fin (r' - 1) → ⨁ k : ℕ,
        ↥(Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k)),
      blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, z) =
        (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).1 x +
          ∑ ℓ, (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).2 ℓ (z ℓ) := by
    intro x z
    have h1 : ∀ y, blowupDecompositionMap Y.hom n r' JJ hr' hrn (y, 0) =
        (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).1 y := by
      intro y
      rw [blowupDecompositionMapComponents_fst]
      simp
    have h2 : ∀ (ℓ : Fin (r' - 1)) w,
        blowupDecompositionMap Y.hom n r' JJ hr' hrn (0, Pi.single ℓ w) =
          (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).2 ℓ w := by
      intro ℓ w
      rw [blowupDecompositionMapComponents_snd]
      simp
    have hsum : (∑ ℓ : Fin (r' - 1),
          ((0, Pi.single ℓ (z ℓ)) :
            (⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)) ×
              (Fin (r' - 1) → ⨁ k : ℕ, ↥(Cohomology ℚ
                (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k)))) =
        (0, z) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.univ_sum_single]
    calc blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, z)
        = blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, 0) +
            blowupDecompositionMap Y.hom n r' JJ hr' hrn (0, z) := by
          rw [← map_add]
          congr 1
          exact Prod.ext (by simp) (by simp)
      _ = (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).1 x +
            blowupDecompositionMap Y.hom n r' JJ hr' hrn
              (∑ ℓ : Fin (r' - 1), ((0, Pi.single ℓ (z ℓ)) :
                (⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)) ×
                  (Fin (r' - 1) → ⨁ k : ℕ, ↥(Cohomology ℚ
                    (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k)))) := by
          rw [h1, hsum]
      _ = (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).1 x +
            ∑ ℓ, (blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).2 ℓ (z ℓ) := by
          rw [map_sum]
          congr 1
          exact Finset.sum_congr rfl (fun ℓ _ => h2 ℓ (z ℓ))
  have hfstcomp : ∀ (x : ⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)) (m' : ℕ),
      ((blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).1 x) m' =
        (cohomologyMap ℚ m'
          (TopCat.ofHom (Point.continuousMap
            (Over.homMk JJ.blowUpπ rfl :
              Over.mk (JJ.blowUpπ ≫ Y.hom) ⟶ Over.mk Y.hom)))) (x m') := by
    intro x m'
    rw [blowupDecompositionMapComponents_fst_eq_lmap, DirectSum.lmap_apply]
  have hsndcomp : ∀ (ℓ : Fin (r' - 1))
      (w : ⨁ k : ℕ, ↥(Cohomology ℚ
        (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k)) (m' : ℕ),
      ((blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).2 ℓ w) m' =
        if h : 2 * ℓ.val + 2 ≤ m' then
          blowupDecompositionExceptional Y.hom n r' JJ hr' hrn ℓ.val m' h
            (w (m' - 2 * ℓ.val - 2))
        else 0 := by
    intro ℓ w m'
    induction w using DirectSum.induction_on with
    | zero =>
      by_cases h : 2 * ℓ.val + 2 ≤ m' <;> simp [h]
    | of d β =>
      have hcomp_lof : ((blowupDecompositionMapComponents Y.hom n r' JJ hr' hrn).2 ℓ
            (DirectSum.lof ℚ ℕ _ d β)) =
          DirectSum.lof ℚ ℕ _ (d + 2 * ℓ.val + 2)
            (blowupDecompositionExceptional Y.hom n r' JJ hr' hrn ℓ.val
              (d + 2 * ℓ.val + 2) (by omega)
              ((eqToIso (congrArg (Cohomology ℚ
                  (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))))
                (show d = d + 2 * ℓ.val + 2 - 2 * ℓ.val - 2 by omega))).toLinearEquiv β)) := by
        have h := LinearMap.ext_iff.mp
          (blowupDecompositionMapComponents_snd_lof Y.hom n r' JJ hr' hrn ℓ d) β
        simpa [LinearMap.comp_apply] using h
      rw [← DirectSum.lof_eq_of (R := ℚ)]
      rw [hcomp_lof]
      by_cases hm' : m' = d + 2 * ℓ.val + 2
      · subst hm'
        have hidx : d + 2 * ℓ.val + 2 - 2 * ℓ.val - 2 = d := by omega
        simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same,
          dif_pos (show 2 * ℓ.val + 2 ≤ d + 2 * ℓ.val + 2 by omega),
          DirectSum.of_apply, dif_pos hidx.symm,
          Stacks.ModuleCat.eqToIso_toLinearEquiv_apply, eqRec_eq_cast]
        congr 1
        exact Stacks.ModuleCat.eqToHom_apply_of_heq
          (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))))
            (show d = d + 2 * ℓ.val + 2 - 2 * ℓ.val - 2 by omega)) _ _ (cast_heq _ _).symm
      · by_cases h : 2 * ℓ.val + 2 ≤ m'
        · have hne : m' - 2 * ℓ.val - 2 ≠ d := by omega
          rw [dif_pos h, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm',
            DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne, map_zero]
        · rw [dif_neg h, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm']
    | add w₁ w₂ ih₁ ih₂ =>
      by_cases h : 2 * ℓ.val + 2 ≤ m' <;>
        simp [h, map_add, DFinsupp.add_apply, ih₁, ih₂]
  have hcomp : ∀ (x : ⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k))
      (z : Fin (r' - 1) → ⨁ k : ℕ,
        ↥(Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k))
      (m' : ℕ),
      (blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, z)) m' =
        (cohomologyMap ℚ m'
          (TopCat.ofHom (Point.continuousMap
            (Over.homMk JJ.blowUpπ rfl :
              Over.mk (JJ.blowUpπ ≫ Y.hom) ⟶ Over.mk Y.hom)))) (x m') +
        ∑ ℓ, (if h : 2 * ℓ.val + 2 ≤ m' then
          blowupDecompositionExceptional Y.hom n r' JJ hr' hrn ℓ.val m' h
            (z ℓ (m' - 2 * ℓ.val - 2)) else 0) := by
    intro x z m'
    rw [hdecomp, DFinsupp.add_apply, DFinsupp.finsetSum_apply, hfstcomp]
    congr 1
    exact Finset.sum_congr rfl (fun ℓ _ => hsndcomp ℓ (z ℓ) m')
  set Dm : Type := (Cohomology ℚ (TopCat.of (ComplexPoint Y)) m : Type) ×
    (Π ℓ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m},
      (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
        (m - 2 * ℓ.val.val - 2) : Type)) with hDm
  set Im : Dm →ₗ[ℚ]
      ((⨁ k : ℕ, ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)) ×
        (Fin (r' - 1) → ⨁ k : ℕ, ↥(Cohomology ℚ
          (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) k))) :=
    LinearMap.prod
      ((DirectSum.lof ℚ ℕ _ m).comp (LinearMap.fst ℚ _ _))
      (LinearMap.pi fun ℓ : Fin (r' - 1) => if h : 2 * ℓ.val + 2 ≤ m then
        (DirectSum.lof ℚ ℕ _ (m - 2 * ℓ.val - 2)).comp
          ((LinearMap.proj (⟨ℓ, h⟩ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m})).comp
            (LinearMap.snd ℚ _ _))
        else 0) with hIm
  have hIm1 : ∀ a : Dm, (Im a).1 = DirectSum.lof ℚ ℕ _ m a.1 := fun a => rfl
  have hIm2 : ∀ (a : Dm) (ℓ : Fin (r' - 1)), (Im a).2 ℓ =
      if h : 2 * ℓ.val + 2 ≤ m then
        DirectSum.lof ℚ ℕ _ (m - 2 * ℓ.val - 2) (a.2 ⟨ℓ, h⟩)
      else 0 := by
    intro a ℓ
    by_cases h : 2 * ℓ.val + 2 ≤ m <;> simp [hIm, hDm, h] <;> exact rfl
  set Fm : Dm →ₗ[ℚ] ↥(Cohomology ℚ
      (TopCat.of (ComplexPoint (Over.mk (JJ.blowUpπ ≫ Y.hom)))) m) :=
    (DirectSum.component ℚ ℕ _ m).comp
      ((blowupDecompositionMap Y.hom n r' JJ hr' hrn).comp Im) with hFm
  have hFm_apply : ∀ a : Dm, Fm a =
      (blowupDecompositionMap Y.hom n r' JJ hr' hrn (Im a)) m := fun a => rfl
  have hBIm0_of_Fm0 : ∀ a : Dm, Fm a = 0 →
      blowupDecompositionMap Y.hom n r' JJ hr' hrn (Im a) = 0 := by
    intro a ha
    apply DFinsupp.ext
    intro m'
    rw [DFinsupp.zero_apply]
    by_cases hm' : m' = m
    · subst hm'
      rw [← hFm_apply a]
      exact ha
    · have hcompIm := hcomp (Im a).1 (Im a).2 m'
      rw [Prod.eta] at hcompIm
      rw [hcompIm]
      have h1 : (DirectSum.lof ℚ ℕ (fun k => ↥(Cohomology ℚ (TopCat.of (ComplexPoint Y)) k)) m a.1) m' = 0 := by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm']
      rw [hIm1, h1, map_zero, zero_add]
      apply Finset.sum_eq_zero
      intro ℓ _
      by_cases h1' : 2 * ℓ.val + 2 ≤ m' <;> by_cases h2' : 2 * ℓ.val + 2 ≤ m
      · rw [dif_pos h1', hIm2, dif_pos h2', DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (show m' - 2 * ℓ.val - 2 ≠ m - 2 * ℓ.val - 2 by omega),
          map_zero]
      · rw [dif_pos h1', hIm2, dif_neg h2']
        simp
      · rw [dif_neg h1']
      · rw [dif_neg h1']
  have hFmBij : Function.Bijective Fm := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      have hIm0 : Im a = 0 :=
        hBbij.injective (by rw [hBIm0_of_Fm0 a ha, map_zero])
      apply Prod.ext
      · have h1 : a.1 = ((Im a).1) m := by
          rw [hIm1, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rw [h1, hIm0]
        simp
      · show a.2 = 0
        funext ℓ
        have e1 : a.2 ℓ = ((Im a).2 ℓ.val) (m - 2 * ℓ.val.val - 2) := by
          rw [hIm2, dif_pos ℓ.property, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rw [e1, hIm0]
        simp
    · intro b
      obtain ⟨⟨x, z⟩, hxzb⟩ :=
        (LinearEquiv.ofBijective _ hBbij).surjective (DirectSum.lof ℚ ℕ _ m b)
      have hxzb' : blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, z) =
          DirectSum.lof ℚ ℕ _ m b := hxzb
      set a : Dm := (x m, fun ℓ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m} =>
        z ℓ.val (m - 2 * ℓ.val.val - 2)) with ha
      refine ⟨a, ?_⟩
      have ha2 : ∀ ℓ : Fin (r' - 1), ((Im a).2 ℓ) (m - 2 * ℓ.val - 2) =
          if h : 2 * ℓ.val + 2 ≤ m then z ℓ (m - 2 * ℓ.val - 2) else 0 := by
        intro ℓ
        by_cases hℓ : 2 * ℓ.val + 2 ≤ m
        · rw [hIm2, dif_pos hℓ, DirectSum.lof_eq_of, DirectSum.of_eq_same]
          simp [ha, dif_pos hℓ]
        · rw [hIm2, dif_neg hℓ]
          simp [dif_neg hℓ]
      have hFm_a : Fm a = (blowupDecompositionMap Y.hom n r' JJ hr' hrn (x, z)) m := by
        rw [hFm_apply]
        have h1 := hcomp (Im a).1 (Im a).2 m
        rw [Prod.eta] at h1
        have h2 := hcomp x z m
        rw [h1, h2]
        congr 1
        · congr 1
          rw [hIm1]
          simp [ha, DirectSum.lof_eq_of]
        · apply Finset.sum_congr rfl
          intro ℓ _
          by_cases hℓ : 2 * ℓ.val + 2 ≤ m
          · have h2ℓ := ha2 ℓ
            rw [dif_pos hℓ] at h2ℓ
            rw [dif_pos hℓ, dif_pos hℓ, h2ℓ]
          · rw [dif_neg hℓ, dif_neg hℓ]
      rw [hFm_a, hxzb']
      simp [DirectSum.lof_eq_of]
  haveI : ∀ ℓ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m}, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
        (m - 2 * ℓ.val.val - 2)) := fun ℓ => hfinZ _
  have hfinDm : Module.finrank ℚ Dm =
      Module.finrank ℚ (Cohomology ℚ (TopCat.of (ComplexPoint Y)) m) +
      ∑ ℓ ∈ Finset.range (r' - 1), (if 2 * ℓ + 2 ≤ m then
        Module.finrank ℚ (Cohomology ℚ
          (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) (m - 2 * ℓ - 2))
        else 0) := by
    show Module.finrank ℚ ((Cohomology ℚ (TopCat.of (ComplexPoint Y)) m : Type) ×
      (Π ℓ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m},
        (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
          (m - 2 * ℓ.val.val - 2) : Type))) = _
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    congr 1
    calc (∑ ℓ : {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m},
          Module.finrank ℚ (Cohomology ℚ
            (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
            (m - 2 * ℓ.val.val - 2)))
        = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (r' - 1) => 2 * ℓ.val + 2 ≤ m),
            Module.finrank ℚ (Cohomology ℚ
              (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
              (m - 2 * ℓ.val - 2)) := by
          have huniv : (Finset.univ : Finset {ℓ : Fin (r' - 1) // 2 * ℓ.val + 2 ≤ m}) =
              Finset.subtype (fun ℓ : Fin (r' - 1) => 2 * ℓ.val + 2 ≤ m) Finset.univ := by
            ext x
            simp [Finset.mem_subtype, x.property]
          rw [← Finset.sum_subtype_eq_sum_filter, ← huniv]
      _ = ∑ ℓ : Fin (r' - 1), (if 2 * ℓ.val + 2 ≤ m then
            Module.finrank ℚ (Cohomology ℚ
              (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom))))
              (m - 2 * ℓ.val - 2)) else 0) := Finset.sum_filter _ _
      _ = ∑ ℓ ∈ Finset.range (r' - 1), (if 2 * ℓ + 2 ≤ m then
            Module.finrank ℚ (Cohomology ℚ
              (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) (m - 2 * ℓ - 2))
            else 0) :=
          Fin.sum_univ_eq_sum_range (fun j => if 2 * j + 2 ≤ m then
            Module.finrank ℚ (Cohomology ℚ
              (TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))) (m - 2 * j - 2))
            else 0) (r' - 1)
  rw [← (LinearEquiv.ofBijective Fm hFmBij).finrank_eq, hfinDm]

/-- Degreewise complex Betti numbers of a blowup, transferred from the rational
formula: for a smooth projective integral variety `Y` over `ℂ` with an integral
smooth centre of codimension `r ≥ 2`, the complex finrank in degree `m` of the
blowup is the finrank of `Y` plus the sum over `0 ≤ ℓ ≤ r - 2` of the finranks
of the centre in degrees `m - 2ℓ - 2` (zero when `2ℓ + 2 > m`). -/
theorem finrank_singularCohomology_blowup_complex (Y : Over S)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (JJ : Y.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral JJ.subscheme] [Smooth (JJ.subschemeι ≫ Y.hom)]
    (n r' : ℕ) [SmoothOfRelativeDimension n Y.hom]
    [SmoothOfRelativeDimension (n - r') (JJ.subschemeι ≫ Y.hom)]
    (hr' : 2 ≤ r') (hrn : r' ≤ n)
    (hcodimK : topologicalKrullDim Y.left = topologicalKrullDim JJ.subscheme + r')
    (m : ℕ) :
    Module.finrank ℂ
        ((TopCat.of (ComplexPoint (Over.mk (JJ.blowUpπ ≫ Y.hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) =
      Module.finrank ℂ
        ((TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m) +
      ∑ ℓ ∈ Finset.range (r' - 1), (if 2 * ℓ + 2 ≤ m then
        Module.finrank ℂ
          ((TopCat.of (ComplexPoint (Over.mk (JJ.subschemeι ≫ Y.hom)))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (m - 2 * ℓ - 2)) else 0) := by
  haveI : IsProjective (JJ.subschemeι ≫ Y.hom) :=
    closedSubscheme_isProjective ℂ Y.hom JJ.subschemeι
  haveI : IsProjective (JJ.blowUpπ ≫ Y.hom) := (blowup_projectivity JJ).2
  haveI hBlDim : SmoothOfRelativeDimension n (JJ.blowUpπ ≫ Y.hom) :=
    smoothOfRelativeDimension_blowUpπ_comp Y.hom n r' JJ hrn
  haveI : SmoothOfRelativeDimension n (Over.mk (JJ.blowUpπ ≫ Y.hom)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension n (JJ.blowUpπ ≫ Y.hom))
  haveI : IsProjective (Over.mk (JJ.blowUpπ ≫ Y.hom)).hom :=
    inferInstanceAs (IsProjective (JJ.blowUpπ ≫ Y.hom))
  haveI : SmoothOfRelativeDimension (n - r') (Over.mk (JJ.subschemeι ≫ Y.hom)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r') (JJ.subschemeι ≫ Y.hom))
  haveI : IsProjective (Over.mk (JJ.subschemeι ≫ Y.hom)).hom :=
    inferInstanceAs (IsProjective (JJ.subschemeι ≫ Y.hom))
  have htr : ∀ (W : Over S) (d : ℕ) [SmoothOfRelativeDimension d W.hom]
      [IsProjective W.hom] (j : ℕ),
      Module.finrank ℚ ((TopCat.of (ComplexPoint W)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j) =
        Module.finrank ℂ ((TopCat.of (ComplexPoint W)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) := by
    intro W d _ _ j
    have hC : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint W) :=
      ComplexPoint.isManifold_omega W d
    haveI : IsManifold (modelWithCornersSelf ℂ (Fin d → ℂ)) ⊤ (ComplexPoint W) := hC
    haveI : CompactSpace (ComplexPoint W) :=
      IsProjective.complexPoint_compactSpace (X := W)
    haveI : T2Space (ComplexPoint W) := IsProjective.complexPoint_t2Space (X := W)
    have hR : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint W) :=
      IsManifold.restrictScalars_of_ne_zero ⊤ (by simp) hC
    haveI : IsManifold (modelWithCornersSelf ℝ (Fin d → ℂ)) ⊤ (ComplexPoint W) := hR
    exact singularCohomology_finrank_rat_eq_complex_of_isManifold
      (modelWithCornersSelf ℝ (Fin d → ℂ)) (ComplexPoint W) j
  have eQ : ∀ (W : Over S) (j : ℕ),
      Module.finrank ℚ (Cohomology ℚ (TopCat.of (ComplexPoint W)) j) =
        Module.finrank ℚ ((TopCat.of (ComplexPoint W)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j) :=
    fun W j => (cochainModelComparison ℚ (TopCat.of (ComplexPoint W)) j).toLinearEquiv.finrank_eq
  have eC : ∀ (W : Over S) (j : ℕ),
      Module.finrank ℂ (Cohomology ℂ (TopCat.of (ComplexPoint W)) j) =
        Module.finrank ℂ ((TopCat.of (ComplexPoint W)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) :=
    fun W j => (cochainModelComparison ℂ (TopCat.of (ComplexPoint W)) j).toLinearEquiv.finrank_eq
  have htrCoh : ∀ (W : Over S) (d : ℕ) [SmoothOfRelativeDimension d W.hom]
      [IsProjective W.hom] (j : ℕ),
      Module.finrank ℚ (Cohomology ℚ (TopCat.of (ComplexPoint W)) j) =
        Module.finrank ℂ (Cohomology ℂ (TopCat.of (ComplexPoint W)) j) := by
    intro W d _ _ j
    rw [eQ, eC]
    exact htr W d j
  rw [← eC (Over.mk (JJ.blowUpπ ≫ Y.hom)) m, ← htrCoh (Over.mk (JJ.blowUpπ ≫ Y.hom)) n m,
    finrank_singularCohomology_blowup_rat Y JJ n r' hr' hrn hcodimK m, eQ Y m, htr Y n m]
  congr 1
  apply Finset.sum_congr rfl
  intro ℓ _
  by_cases h : 2 * ℓ + 2 ≤ m
  · rw [if_pos h, if_pos h, eQ, htr (Over.mk (JJ.subschemeι ≫ Y.hom)) (n - r') (m - 2 * ℓ - 2)]
  · rw [if_neg h, if_neg h]


end HodgeAtoms
