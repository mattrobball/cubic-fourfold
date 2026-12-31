module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.DualClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- **The intrinsic dual class capped with the fundamental class, rank two.** Let `M` be a
compact oriented smooth `n`-manifold (`n ≥ 2`) and `i : Z → M` a smooth embedding of a compact
codimension-two submanifold, with smooth orientations `oSmoothM`, `oSmoothZ` and a homological
orientation `oZ` of `Z` agreeing with `oSmoothZ` (positively, or by the signed-point rule in
dimension zero). For any normal model fibre `P` of finrank `2`, the degree-two intrinsic dual
class of `i` for the induced normal orientation, reindexed to `Fin 2`, capped against the
fundamental class of `M` for the homological orientation `oM` derived from `oSmoothM` as in
the parent statement, is the pushforward along `i` of the fundamental class of `Z` for `oZ`
(native lifted integral coefficients). -/
@[blueprint "oriented_tube_thom_poincare_dual_dual_cap"]
theorem orientedTubeThomPoincareDual_dualCap_rankTwo
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    [CompactSpace ↥Z]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hP : Module.finrank ℝ P = 2)
    (hninf : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ))
    (hf : IsClosed (Set.range ⇑i))
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (oZ : TauCeti.HomologicalOrientation ↥Z (Fin (n - 2) → ℝ) (n - 2))
    (hZPos : ∀ (hd : 0 < n - 2) (z : ↥Z), oZ z =
      Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
          (by omega : (n - 2 - 1) + 1 = n - 2))
        (TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : n - 2 = (n - 2 - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega : n - 2 = (n - 2 - 1) + 1)) z))
    (hZZero : ∀ (hd : n - 2 = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin (n - 2) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin (n - 2))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed) :
    letI := i.normalSpaceFiberBundle hninf hdim
    letI := i.normalSpaceVectorBundle hninf hdim
    ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 (n - 2) n (by omega)
      (i.dualClass hninf hdim hf
        ((i.normalOrientation hninf hdim
          (oSmoothM.reindex (finCongr (by omega : n = (n - 2) + Module.finrank ℝ P)))
          oSmoothZ).reindex (finCongr hP)) hP)).hom
      ((Eq.mp
          (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ)) (by omega : (n - 1) + 1 = n))
          ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
            ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1)))).fundamentalClass
        (Module.finrank_fin_fun ℝ)) =
      oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) i.toContinuousMap := by
  letI := i.normalSpaceFiberBundle hninf hdim
  letI := i.normalSpaceVectorBundle hninf hdim
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · -- Dimension zero for `Z` (`n = 2`): signed points.
    obtain rfl : n = 2 := by omega
    have hE : Module.finrank ℝ (Fin (2 - 2) → ℝ) = 0 :=
      (Module.finrank_fin_fun ℝ).trans (by omega)
    have hV : Module.finrank ℝ (Fin 2 → ℝ) = 1 + 1 :=
      (Module.finrank_fin_fun ℝ).trans (by omega)
    have hreindex := TauCeti.SmoothEmbedding.singularCap_dualClass_reindex_finCongr i
      hninf hdim hf
      (i.normalOrientation hninf hdim
        (oSmoothM.reindex (finCongr (by omega : 2 = (2 - 2) + Module.finrank ℝ P)))
        oSmoothZ) hP (q := 2 - 2) (n := 2) (by omega) (by omega)
    have hTau := TauCeti.SmoothEmbedding.dualClass_cap_fundamentalClass_of_finrank_eq_zero i
      hninf hdim hf hE hV
      (oSmoothM.reindex (finCongr (by omega : 2 = 0 + Module.finrank ℝ P))) oSmoothZ
    have hoZ : oZ = oSmoothZ.toHomologicalOrientationOfZeroDim := by
      apply TauCeti.HomologicalOrientation.ext
      intro z
      rw [TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_apply,
        TauCeti.Manifold.Orientation.localOrientationOfZeroDim_eq_ite oSmoothZ
          (chartAt (Fin (2 - 2) → ℝ) z) (mem_chart_source _ z)
          ((Module.finrank_fin_fun ℝ).trans (by omega : 2 - 2 = 0))]
      have hz := hZZero (by omega) z
      simp only [] at hz
      haveI : IsEmpty (Fin (2 - 2)) := ⟨fun x ↦ absurd x.isLt (by omega)⟩
      by_cases hcond : oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin (2 - 2))).orientation
      · rw [if_pos hcond] at hz
        split_ifs with hgoal
        · exact hz
        · exact absurd (hcond.trans (Module.Basis.orientation_isEmpty _)) hgoal
      · rw [if_neg hcond] at hz
        split_ifs with hgoal
        · exact absurd (hgoal.trans (Module.Basis.orientation_isEmpty _).symm) hcond
        · exact hz
    have hoM : (Eq.mp
          (congrArg (TauCeti.HomologicalOrientation M (Fin 2 → ℝ)) (by omega : (2 - 1) + 1 = 2))
          ((oSmoothM.reindex (finCongr (by omega : 2 = (2 - 1) + 1))).toHomologicalOrientation
            ((Module.finrank_fin_fun ℝ).trans (by omega : 2 = (2 - 1) + 1)))) =
        (((oSmoothM.reindex (finCongr (by omega : 2 = 0 + Module.finrank ℝ P))).reindex
          (finCongr (by omega : 0 + Module.finrank ℝ P = 1 + 1))).toHomologicalOrientation
          hV) := by
      show ((oSmoothM.reindex (finCongr (by omega : 2 = (2 - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega : 2 = (2 - 1) + 1))) = _
      congr 1
      exact (TauCeti.Manifold.Orientation.reindex_finCongr_reindex_finCongr _ _ _).symm
    rw [hreindex, hoM, hoZ]
    exact hTau
  · -- Positive dimension for `Z` (`n = k + 3`).
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hE : Module.finrank ℝ (Fin (k + 3 - 2) → ℝ) = k + 1 :=
      (Module.finrank_fin_fun ℝ).trans (by omega)
    have hV : Module.finrank ℝ (Fin (k + 3) → ℝ) = k + 2 + 1 :=
      (Module.finrank_fin_fun ℝ).trans (by omega)
    have hreindex := TauCeti.SmoothEmbedding.singularCap_dualClass_reindex_finCongr i
      hninf hdim hf
      (i.normalOrientation hninf hdim
        (oSmoothM.reindex (finCongr (by omega : k + 3 = (k + 3 - 2) + Module.finrank ℝ P)))
        oSmoothZ) hP (q := k + 3 - 2) (n := k + 3) (by omega) (by omega)
    have hTau := TauCeti.SmoothEmbedding.dualClass_cap_fundamentalClass i
      hninf hdim hf hE hV
      (oSmoothM.reindex (finCongr (by omega : k + 3 = k + 1 + Module.finrank ℝ P))) oSmoothZ
    have hoZ : oZ = oSmoothZ.toHomologicalOrientation hE := by
      apply TauCeti.HomologicalOrientation.ext
      intro z
      rw [TauCeti.Manifold.Orientation.toHomologicalOrientation_apply]
      have hz := hZPos (by omega) z
      refine hz.trans ?_
      show TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : k + 3 - 2 = (k + 3 - 2 - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega : k + 3 - 2 = (k + 3 - 2 - 1) + 1)) z =
        TauCeti.localOrientationOfManifoldOrientation oSmoothZ hE z
      rw [show finCongr (by omega : k + 3 - 2 = (k + 3 - 2 - 1) + 1) = Equiv.refl _
            from finCongr_refl,
        TauCeti.Manifold.Orientation.reindex_refl]
    have hoM : (Eq.mp
          (congrArg (TauCeti.HomologicalOrientation M (Fin (k + 3) → ℝ))
            (by omega : (k + 3 - 1) + 1 = k + 3))
          ((oSmoothM.reindex (finCongr (by omega : k + 3 = (k + 3 - 1) + 1))).toHomologicalOrientation
            ((Module.finrank_fin_fun ℝ).trans (by omega : k + 3 = (k + 3 - 1) + 1)))) =
        (((oSmoothM.reindex (finCongr (by omega : k + 3 = k + 1 + Module.finrank ℝ P))).reindex
          (finCongr (by omega : k + 1 + Module.finrank ℝ P = k + 2 + 1))).toHomologicalOrientation
          hV) := by
      show ((oSmoothM.reindex (finCongr (by omega : k + 3 = (k + 3 - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega : k + 3 = (k + 3 - 1) + 1))) = _
      congr 1
      exact (TauCeti.Manifold.Orientation.reindex_finCongr_reindex_finCongr _ _ _).symm
    rw [hreindex, hoM, hoZ]
    exact hTau

end HodgeAtoms
