module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.evaluated_section_nonvanishing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleOnSite
import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeModuleSemilinear
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The evaluated images of the standard chart generators of `O(1)` are nowhere-vanishing
holomorphic sections on the standard analytic charts, hence form local frames there. -/
theorem evaluatedSection_standardFrame (m : ℕ)
    [GradedRing (ComplexProjectiveSpace.UniversalGrading m)]
    (Y : Over (Spec ↧ℂ))
    [SmoothOfRelativeDimension m Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z : ComplexPoint Y, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin m → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (V : Y.left.Opens) (sec : Γ(Y.left, V)) (z : ComplexPoint Y) (hz : a z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _ (op ((Opens.map a).obj V))
        (φ.hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 Y) z))
    [(PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    (projMap : Y.left ⟶ Proj (ComplexProjectiveSpace.UniversalGrading m))
    (hInv : TauCeti.SheafOfModules.IsInvertible
      ((Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
    [ContMDiffVectorBundle ω ℂ
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback projMap).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩).Fiber
      𝓘(ℂ, Fin m → ℂ)]
    (eIso : (SheafOfModules.pullback φ).obj
        ((Scheme.Modules.pullback projMap).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)) ≅
      holomorphicSectionSheaf m (ComplexPoint Y) ℂ _
        (generalAnalyticLineBundle Y
          ⟨(Scheme.Modules.pullback projMap).obj
            (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩))
    (he : readsEvaluatedSectionCoefficient Y Y (𝟙 Y) m
      ((Scheme.Modules.pullback projMap).obj
        (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)) a φ
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        ((Scheme.Modules.pullback projMap).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1)))
      (generalAnalyticLineBundle Y
        ⟨(Scheme.Modules.pullback projMap).obj
          (Proj.twistingSheaf (ComplexProjectiveSpace.UniversalGrading m) 1), hInv⟩) eIso) :
    let 𝒜 : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (m + 1)) (ULift ℤ)) :=
      ComplexProjectiveSpace.UniversalGrading m
    let U_proj (t : Fin (m + 1)) : (Proj 𝒜).Opens :=
      Proj.basicOpen 𝒜 (MvPolynomial.X t)
    let U_alg (t : Fin (m + 1)) : Y.left.Opens :=
      projMap ⁻¹ᵁ U_proj t
    let U_an (t : Fin (m + 1)) : TopologicalSpace.Opens (ComplexPoint Y) :=
      (Opens.map a).obj (U_alg t)
    let hX_mem (t : Fin (m + 1)) : MvPolynomial.X t ∈ 𝒜 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := ULift ℤ) t)
    let O1_proj : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 1
    let O1_alg : Y.left.Modules := (Scheme.Modules.pullback projMap).obj O1_proj
    let x_proj (t : Fin (m + 1)) : Γ(O1_proj, U_proj t) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X t) (hX_mem t) (U_proj t) le_rfl
    let x_alg (t : Fin (m + 1)) : Γ(O1_alg, U_alg t) :=
      (((Scheme.Modules.pullbackPushforwardAdjunction projMap).unit.app O1_proj).val.app
        (op (U_proj t))) (x_proj t)
    let ψ : O1_alg ⟶ (SheafOfModules.pushforward φ).obj
        (holomorphicSectionSheaf m (ComplexPoint Y) ℂ _
          (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩)) :=
      (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app O1_alg ≫
        (SheafOfModules.pushforward φ).map eIso.hom
    ∃ s : ∀ i : Fin (m + 1), LocalFrame m (ComplexPoint Y)
        (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber (U_an i),
      ∀ (i : Fin (m + 1)) (z : U_an i),
        (s i).toSection z =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
            (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
            (ψ.val.app (op (U_alg i)) (x_alg i)) z := by
  intro 𝒜 U_proj U_alg U_an hX_mem O1_proj O1_alg x_proj x_alg ψ
  have hsub : ∀ a b : GradedRing 𝒜, a = b := by
    intro a b
    cases a
    cases b
    rename_i a1 a2 b1 b2
    cases a2
    cases b2
    rename_i d1 hl1 hr1 d2 hl2 hr2
    have hd : d1 = d2 := by
      funext x
      have h' := congrArg d1 ((hl1 x).trans (hl2 x).symm)
      rwa [hr1 (d1 x), hr1 (d2 x)] at h'
    subst hd
    rfl
  have hP : (inferInstanceAs (GradedRing 𝒜)) =
      MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := ULift ℤ) := hsub _ _
  haveI : TauCeti.SheafOfModules.IsInvertible (Proj.twistingSheaf 𝒜 1) := by
    rw [hP]
    exact AlgebraicGeometry.Proj.isInvertible_twistingSheaf_polynomial 1
  have hlocus : ∀ i : Fin (m + 1),
      AlgebraicGeometry.Scheme.Modules.nonvanishingLocus O1_alg (x_alg i) = U_alg i := by
    intro i
    have hx : x_alg i =
        AlgebraicGeometry.Scheme.Hom.pullbackSections projMap O1_proj (U_proj i) (x_proj i) :=
      (AlgebraicGeometry.Scheme.Hom.pullbackSections_apply (g := projMap) (M := O1_proj)
        (U := U_proj i) (x_proj i)).symm
    have h1 := AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSections
      (M := O1_proj) projMap (x_proj i)
    rw [hx]
    refine Eq.trans h1 ?_
    have h2 : AlgebraicGeometry.Scheme.Modules.nonvanishingLocus O1_proj (x_proj i) =
        U_proj i :=
      AlgebraicGeometry.Proj.twistingSheaf.nonvanishingLocus_chartGenerator 1 (hX_mem i)
        (U_proj i) le_rfl
    rw [h2]
  have hne : ∀ (i : Fin (m + 1)) (z : U_an i),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
        (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
        (ψ.val.app (op (U_alg i)) (x_alg i)) z ≠ 0 := by
    intro i z
    have hz : a z.1 ∈ U_alg i := z.2
    have hiff := evaluatedSection_ne_zero_iff_mem_nonvanishingLocus Y m a ha φ
      ⟨O1_alg, hInv⟩ eIso he (U_alg i) (x_alg i) z.1 hz
    have hmem : Point.underlying (Point.map (𝟙 Y) z.1) ∈
        AlgebraicGeometry.Scheme.Modules.nonvanishingLocus O1_alg (x_alg i) := by
      rw [hlocus i, ← ha z.1]
      exact hz
    exact hiff.mpr hmem
  have hdiff : ∀ i : Fin (m + 1),
      ContMDiff 𝓘(ℂ, Fin m → ℂ) ((𝓘(ℂ, Fin m → ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun z : U_an i => (⟨z.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
            (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
            (ψ.val.app (op (U_alg i)) (x_alg i)) z⟩ :
          TotalSpace ℂ (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber)) := by
    intro i
    have h : ContMDiff 𝓘(ℂ, Fin m → ℂ) ((𝓘(ℂ, Fin m → ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun z : U_an i => (⟨z.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
            (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
            (ψ.val.app (op (U_alg i)) (x_alg i)) z⟩ :
          TotalSpace ℂ (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber)) :=
      TauCeti.holomorphicSectionSheaf.contMDiff (I := 𝓘(ℂ, Fin m → ℂ)) (F := ℂ)
        (V := (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber) (U := op (U_an i))
        (ψ.val.app (op (U_alg i)) (x_alg i))
    exact h
  refine ⟨fun i => ⟨fun z => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ) ℂ
      (generalAnalyticLineBundle Y ⟨O1_alg, hInv⟩).Fiber
      (ψ.val.app (op (U_alg i)) (x_alg i)) z,
    LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff _ (hne i) (hdiff i)⟩, fun i z => rfl⟩

end HodgeAtoms
