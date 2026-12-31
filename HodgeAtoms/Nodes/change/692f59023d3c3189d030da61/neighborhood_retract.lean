module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.Category.TopPair
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.projectiveSpaceDirectProjSmoothOfRelativeDimension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import Mathlib.Topology.Instances.ENat

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- In any topological model of the smooth cubic pair, the cubic subspace has an open
neighbourhood into which its inclusion is a homotopy equivalence. -/
@[blueprint "cubic_analytic_neighborhood_retract"]
theorem cubicAnalyticNeighborhoodRetract
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    {Y : TopCat} (A : Set Y) :
    let X := complexAnalytification.obj
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P5 := complexAnalytification.obj
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    let i : X ⟶ P5 := complexAnalytification.map
      (Over.homMk (cubicHypersurfaceInclusion F hF hhom)
        (HodgeAtoms.cubicHypersurfaceInclusion_comp_structure F hF hhom))
    ∀ hi : IsEmbedding i, (TopPair.of i hi ≅ TopPair.ofSubset A) →
      ∃ (W : Set Y) (hAW : A ⊆ W), IsOpen W ∧
        ∃ e : ContinuousMap.HomotopyEquiv A W, e.toFun = ContinuousMap.inclusion hAW := by
  dsimp only
  intro hi hpair
  let Xsch := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let Psch := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  let iOver : Xsch ⟶ Psch :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom)
      (HodgeAtoms.cubicHypersurfaceInclusion_comp_structure F hF hhom)
  have hXsm : SmoothOfRelativeDimension 4 Xsch.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have hPsm : SmoothOfRelativeDimension 5 Psch.hom := by
    rw [show Psch.hom = Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from rfl, Proj.toSpecCoeff_def]
    change SmoothOfRelativeDimension 5
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
        Scheme.Spec.map
          (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toCommRingCatIso.hom.op)
    exact projectiveSpaceDirectProjSmoothOfRelativeDimension
  let _ := hXsm
  let _ := hPsm
  have _ : IsClosedImmersion iOver.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have _ : IsProjective Psch.hom := by
    obtain ⟨e, he⟩ := cubicAmbientProjectiveSpaceComparison
    have hIso : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
    have hImm : IsClosedImmersion e.hom := {
      isClosedEmbedding := Homeomorph.isClosedEmbedding <|
        TopCat.homeoOfIso (asIso e.hom.base)
      stalkMap_surjective := fun _ ↦ (ConcreteCategory.bijective_of_isIso _).2
    }
    exact ⟨⟨{
      ambientDimension := 5
      immersion := e.hom
      isClosedImmersion := hImm
      immersion_toBase := he.trans (Proj.toSpecCoeff_def _).symm
    }⟩⟩
  have hManX : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ∞ (ComplexPoint Xsch) :=
    (ComplexPoint.isManifold_omega (X := Xsch) (d := 4)).of_le (by simp)
  have hManP : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ∞ (ComplexPoint Psch) :=
    (ComplexPoint.isManifold_omega (X := Psch) (d := 5)).of_le (by simp)
  have _ : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Xsch) :=
    hManX.restrictScalars ℝ
  have _ : IsManifold 𝓘(ℝ, Fin 5 → ℂ) ∞ (ComplexPoint Psch) :=
    hManP.restrictScalars ℝ
  have _ : SecondCountableTopology (ComplexPoint Psch) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint Psch)
  have hhol : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
      (Point.map iOver) :=
    closedImmersion_complexPoint_isSmoothEmbedding iOver 5 4
  have hreal : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞
      (Point.map iOver) :=
    (hhol.of_le (n := ∞) (by simp)).restrictScalars ℝ (by simp)
  let emb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) ∞
      (ComplexPoint Xsch) (ComplexPoint Psch) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map iOver) hreal
  obtain ⟨W0, hW0, _, e0, he0⟩ :=
    emb.exists_homotopyEquiv_subset isOpen_univ (Set.subset_univ _)
  -- `TopPair.Hom.fst` is an abbreviation, not a projection of the underlying comma hom.
  let αHome : ComplexPoint Psch ≃ₜ Y := {
    toFun := fun x => TopPair.Hom.fst hpair.hom x
    invFun := fun y => TopPair.Hom.fst hpair.inv y
    left_inv := fun x =>
      ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst hpair.hom_inv_id) x
    right_inv := fun y =>
      ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst hpair.inv_hom_id) y
    continuous_toFun := (TopPair.Hom.fst hpair.hom).hom.continuous_toFun
    continuous_invFun := (TopPair.Hom.fst hpair.inv).hom.continuous_toFun
  }
  let βHome : ComplexPoint Xsch ≃ₜ A := {
    toFun := fun x => TopPair.Hom.snd hpair.hom x
    invFun := fun a => TopPair.Hom.snd hpair.inv a
    left_inv := fun x =>
      ConcreteCategory.congr_hom (congrArg TopPair.Hom.snd hpair.hom_inv_id) x
    right_inv := fun a =>
      ConcreteCategory.congr_hom (congrArg TopPair.Hom.snd hpair.inv_hom_id) a
    continuous_toFun := (TopPair.Hom.snd hpair.hom).hom.continuous_toFun
    continuous_invFun := (TopPair.Hom.snd hpair.inv).hom.continuous_toFun
  }
  have hpt (x : ComplexPoint Xsch) :
      emb x = (complexAnalytification.map iOver :
        ComplexPoint Xsch → ComplexPoint Psch) x := by
    rw [TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]
    rfl
  have hpair_apply (x : ComplexPoint Xsch) :
      (βHome x : Y) = αHome ((complexAnalytification.map iOver) x) :=
    TopPair.Hom.w_apply hpair.hom x
  have hAW : A ⊆ αHome '' W0 := by
    intro a ha
    refine ⟨emb (βHome.symm ⟨a, ha⟩), ?_, ?_⟩
    · rw [← he0]
      exact (e0 _).property
    · rw [hpt, ← hpair_apply]
      simp
  refine ⟨αHome '' W0, hAW, αHome.isOpenMap W0 hW0,
    βHome.symm.toHomotopyEquiv.trans (e0.trans (αHome.image W0).toHomotopyEquiv), ?_⟩
  ext a
  simp only [ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.image_apply_coe, ContinuousMap.inclusion_apply_coe]
  rw [he0, hpt, ← hpair_apply]
  simp

end HodgeAtoms
