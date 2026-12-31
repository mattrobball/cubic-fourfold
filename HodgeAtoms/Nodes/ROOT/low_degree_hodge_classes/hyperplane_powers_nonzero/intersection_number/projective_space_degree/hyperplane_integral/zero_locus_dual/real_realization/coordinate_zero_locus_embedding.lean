module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Embedding
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.NormalSpace
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
public import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.coordinate_zero_locus_homeomorph

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The zero locus of the last homogeneous coordinate section on `CP (m + 1)`, for its real
model charted space transported along `Phi` from the complex charts, is the range of the
zero-extension embedding `j : CP m → CP (m + 1)`; with the canonical transverse zero-set
atlas it is a compact smooth manifold, its inclusion (the canonical smooth embedding of the
transverse zero set) has tangent range the kernel of the section linearization, and `j`
induces a homeomorphism onto it. -/
@[blueprint "projectiveHyperplane_zeroLocus_embedding"]
theorem projectiveHyperplane_zeroLocus_embedding (m : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    let f := Function.ExtendByZero.linearMap ℂ ℂ
      (Fin.castSucc : Fin (m + 1) → Fin (m + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let j : C(CP m, CP (m + 1)) :=
      ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    let Phi : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * (m + 1)) → ℝ) :=
      ((Complex.piBasisOneI (m + 1)).reindex (finCongr (by ring))).equivFunL
    let e := Phi.toHomeomorph.chartedSpaceComp (CP (m + 1))
    letI : ChartedSpace (Fin (2 * (m + 1)) → ℝ) (CP (m + 1)) := e
    ∀ [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (CP (m + 1))]
      [ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)]
      (s : ContMDiffSection 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ℂ ∞ V.Fiber)
      (hreg : TauCeti.IsRegularSectionParameter (X := Fin (2 * (m + 1)) → ℝ) (Λ := Unit)
        (M := (CP (m + 1))) (B := (CP (m + 1))) (F := ℂ) (E := V.Fiber)
        (fun z : (CP (m + 1)) × Unit => z.1) (fun z => s z.1) ())
      (hs : ∀ x : CP (m + 1), s x = Projectivization.homogeneousSection 1
        (MvPolynomial.X (Fin.last (m + 1))) x),
    let hm : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let hsm : ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)
        (𝓘(ℝ, Fin (2 * (m + 1)) → ℝ).prod (modelWithCornersSelf ℝ ℂ)) ∞
        (fun x => (⟨x, s x⟩ : Bundle.TotalSpace ℂ V.Fiber)) := s.contMDiff
    let hsurj : ∀ x : CP (m + 1), s x = 0 → Function.Surjective
        ⇑(TauCeti.sectionLinearization 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun x => s x) x) :=
      fun x hx => (TauCeti.isRegularSectionParameter_iff.mp hreg) x hx
    let hE : Module.finrank ℝ (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) + Module.finrank ℝ ℂ =
        Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) := by
      simp only [Module.finrank_fin_fun, Complex.finrank_real_complex]
      omega
    letI : ChartedSpace (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥{x : CP (m + 1) | s x = 0} :=
      SymplecticGeometry.transverseZeroSetChartedSpace hm hsm hsurj hE
    {x : CP (m + 1) | s x = 0} = Set.range j ∧
    (∃ eHomeo : (CP m) ≃ₜ ↥{x : CP (m + 1) | s x = 0},
      ∀ x : CP m, (eHomeo x : CP (m + 1)) = j x) ∧
    IsManifold 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ∞ ↥{x : CP (m + 1) | s x = 0} ∧
    CompactSpace ↥{x : CP (m + 1) | s x = 0} ∧
    (∀ z : ↥{x : CP (m + 1) | s x = 0},
      TauCeti.SmoothEmbedding.ofTransverseSection hm hsm hsurj hE z = (z : CP (m + 1))) ∧
    ∀ z : ↥{x : CP (m + 1) | s x = 0},
      (TauCeti.SmoothEmbedding.ofTransverseSection hm hsm hsurj hE).isImmersion.tangentRange
          z hm =
        LinearMap.ker (TauCeti.sectionLinearization (F := ℂ)
          𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (fun y : CP (m + 1) => y)
          (fun y => s y)
          (TauCeti.SmoothEmbedding.ofTransverseSection hm hsm hsurj hE z)).toLinearMap := by
  intro V f hf j Phi e instM instVB s hreg hs
  letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
  haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  letI : ChartedSpace (Fin (2 * (m + 1)) → ℝ) (CP (m + 1)) := e
  letI := instM
  letI := instVB
  have hset : {x : CP (m + 1) | s x = 0} =
      {x : CP (m + 1) | Projectivization.homogeneousSection 1
        (MvPolynomial.X (Fin.last (m + 1))) x = 0} :=
    Set.ext fun x => by
      show s x = 0 ↔ Projectivization.homogeneousSection 1
        (MvPolynomial.X (Fin.last (m + 1))) x = 0
      rw [hs x]
      exact Iff.rfl
  obtain ⟨hrange, _⟩ := projectiveHyperplane_zeroLocus_homeomorph m
  have hrange_goal : {x : CP (m + 1) | s x = 0} = Set.range j := hset.trans hrange
  have hHomeo : ∃ eHomeo : (CP m) ≃ₜ ↥{x : CP (m + 1) | s x = 0},
      ∀ x : CP m, (eHomeo x : CP (m + 1)) = j x := by
    rw [hset]
    exact (projectiveHyperplane_zeroLocus_homeomorph m).2
  have hm' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsm' := s.contMDiff
  have hsurj' : ∀ x : CP (m + 1), s x = 0 → Function.Surjective
      ⇑(TauCeti.sectionLinearization 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun x => s x) x) :=
    fun x hx => (TauCeti.isRegularSectionParameter_iff.mp hreg) x hx
  have hE' : Module.finrank ℝ (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) + Module.finrank ℝ ℂ =
      Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) := by
    simp only [Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega
  haveI : ChartedSpace (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥{x : CP (m + 1) | s x = 0} :=
    SymplecticGeometry.transverseZeroSetChartedSpace hm' hsm' hsurj' hE'
  have hcomp : IsCompact {x : CP (m + 1) | s x = 0} := by
    rw [hrange_goal]
    exact isCompact_range j.continuous
  refine ⟨hrange_goal, hHomeo, ?_,
    isCompact_iff_compactSpace.mp hcomp, ?_, ?_⟩
  · exact SymplecticGeometry.isManifold_transverseZeroSet hm' hsm' hsurj' hE'
  · intro z
    exact congrFun (TauCeti.SmoothEmbedding.coe_ofTransverseSection hm' hsm' hsurj' hE') z
  · intro z
    exact TauCeti.SmoothEmbedding.tangentRange_ofTransverseSection hm' hsm' hsurj' hE' z

end HodgeAtoms
