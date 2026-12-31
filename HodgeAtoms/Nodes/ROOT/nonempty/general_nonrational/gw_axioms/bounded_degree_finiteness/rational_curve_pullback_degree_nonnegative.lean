module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Noetherian
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison


@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The pullback of an ample sheaf along a rational curve has nonnegative Euler degree. -/
@[blueprint "rational_curve_pullback_degree_nonnegative"]
theorem rationalCurvePullbackDegreeNonnegative
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A) :
    let S := Spec (.of ℂ)
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p
    ∀ g : Over.mk p ⟶ Y.over,
      0 ≤ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A).eulerDegree ℂ := by
  dsimp
  let S := Spec (.of ℂ)
  let p := ProjectiveSpace.toBase (Fin 2) S
  letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  letI : IsNoetherian (Over.mk p).left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType p
  let P : Over S := Over.mk p
  letI : P.left.Over S := ⟨P.hom⟩
  haveI : IsIntegral (standardProjectiveO1 1).1.left :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 1).1
  haveI : IsIntegral P.left :=
    IsIntegral.of_isIso (HodgeAtoms.standardProjectiveComparison 1).hom
  haveI : IsProper (P.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  haveI : SmoothOfRelativeDimension 1 (P.left ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : P.left.IsCurveOver ℂ := Scheme.IsCurveOver.of_smooth ℂ P.left
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (P.left ↘ Spec (.of ℂ)) :=
    ⟨fun y ↦ by
      have hy := (Scheme.Hom.fiberHomeo (P.left ↘ Spec (.of ℂ)) y).isHomeomorph.topologicalKrullDim_eq
      rw [hy]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := P.left) ℂ).le⟩
  intro g
  have hv : (fun _ : Fin 2 => (1 : ℂ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  let q : Spec ↧ℂ ⟶ ProjectiveSpace (Fin 2) (Spec ↧ℂ) :=
    AlgebraicGeometry.ComplexProjectiveSpace.vectorToProjectiveSpace
      (fun _ : Fin 2 => (1 : ℂ)) hv
  let x : (Over.mk p).left := q (IsLocalRing.closedPoint ℂ)
  obtain ⟨n, hn, J, hJ, t, htx, -⟩ :=
    hA.exists_isAffineOpen_nonvanishingLocus (g.left x)
  let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj J
  let sPB : Γ(M.obj, ⊤) :=
    ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app J.obj).app
      ⊤ t
  let s : Γ(M.obj, ⊤) := sPB
  have hsPB : sPB ≠ 0 := by
    have hpre : x ∈ g.left ⁻¹ᵁ J.obj.nonvanishingLocus t := by
      simpa using htx
    have hnonvanish := HodgeAtoms.le_nonvanishingLocus_pullback_unit g.left J.obj t hpre
    intro hs0
    change ((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app J.obj).app ⊤ t = 0 at hs0
    rw [hs0] at hnonvanish
    change x ∈ M.obj.nonvanishingLocus (0 : Γ(M.obj, ⊤)) at hnonvanish
    rw [Scheme.Modules.nonvanishingLocus_zero] at hnonvanish
    simp at hnonvanish
  have hs : s ≠ 0 := by
    intro hs0
    exact hsPB (by simpa [s] using hs0)
  have hdegJ : 0 ≤ M.eulerDegree ℂ :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ M s hs
  have hclass :
      LineBundleClass.mk M =
        (LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A)) ^ n := by
    dsimp [M]
    calc
      LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj J) =
          LineBundleClass.pullback g.left (LineBundleClass.mk J) := by
        rw [LineBundleClass.pullback_mk]
      _ = LineBundleClass.pullback g.left ((LineBundleClass.mk A) ^ n) :=
        congrArg (LineBundleClass.pullback g.left) hJ
      _ = (LineBundleClass.pullback g.left (LineBundleClass.mk A)) ^ n :=
        LineBundleClass.pullback_pow g.left _ n
      _ = (LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A)) ^ n := by
        rw [LineBundleClass.pullback_mk]
  have hpow (N : TauCeti.AlgebraicGeometry.InvertibleSheaf (Over.mk p).left) (m : ℕ) :
      LineBundleClass.eulerDegree ℂ ((LineBundleClass.mk N) ^ m) =
        (m : ℤ) * LineBundleClass.eulerDegree ℂ (LineBundleClass.mk N) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ,
          TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, ih]
        push_cast
        ring
  have hdegree : M.eulerDegree ℂ =
      (n : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A).eulerDegree ℂ := by
    calc
      M.eulerDegree ℂ = LineBundleClass.eulerDegree ℂ (LineBundleClass.mk M) :=
        (LineBundleClass.eulerDegree_mk ℂ M).symm
      _ = LineBundleClass.eulerDegree ℂ
          ((LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A)) ^ n) := by
        rw [hclass]
      _ = (n : ℤ) * LineBundleClass.eulerDegree ℂ
          (LineBundleClass.mk ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A)) :=
        hpow ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A) n
      _ = (n : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A).eulerDegree ℂ :=
        congrArg ((n : ℤ) * ·)
          (LineBundleClass.eulerDegree_mk ℂ
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj A))
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  rw [hdegree] at hdegJ
  nlinarith [hdegJ, hn']

end HodgeAtoms
