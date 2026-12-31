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
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.coordinate_zero_locus_homeomorph

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The zero locus of the last homogeneous coordinate section on `CP (m + 1)`, for its real
model charted space transported along `Phi` from the complex charts and with the canonical
transverse zero-set atlas, is smoothly diffeomorphic to `CP m` (with its underlying real
manifold structure) by a diffeomorphism lying over the zero-extension embedding
`j : CP m → CP (m + 1)`. -/
@[blueprint "projectiveHyperplane_zeroLocus_diffeomorph"]
theorem projectiveHyperplane_zeroLocus_diffeomorph (m : ℕ) :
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
    ∃ eDiff : (CP m) ≃ₘ^∞⟮𝓘(ℝ, Fin m → ℂ), 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ)⟯
        ↥{x : CP (m + 1) | s x = 0},
      ∀ x : CP m, (eDiff x : CP (m + 1)) = j x := by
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
  have hrange_goal : {x : CP (m + 1) | s x = 0} = Set.range j :=
    hset.trans (projectiveHyperplane_zeroLocus_homeomorph m).1
  have hm' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsm' := s.contMDiff
  have hsurj' : ∀ x : CP (m + 1), s x = 0 → Function.Surjective
      ⇑(TauCeti.sectionLinearization 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) id (fun x => s x) x) :=
    fun x hx => (TauCeti.isRegularSectionParameter_iff.mp hreg) x hx
  have hE' : Module.finrank ℝ (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) + Module.finrank ℝ ℂ =
      Module.finrank ℝ (Fin (2 * (m + 1)) → ℝ) := by
    simp only [Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega
  letI : ChartedSpace (Fin ((2 * (m + 1)) - (1 + 1)) → ℝ) ↥{x : CP (m + 1) | s x = 0} :=
    SymplecticGeometry.transverseZeroSetChartedSpace hm' hsm' hsurj' hE'
  -- The identity diffeomorphism from the real model on the complex space to the
  -- `Phi`-transported charts, as in the ambient real-model construction.
  let PhiD : (Fin (m + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ)⟯
      (Fin (2 * (m + 1)) → ℝ) := Phi.toDiffeomorph
  let Psi := PhiD.chartedSpaceCompDiffeomorph (CP (m + 1))
  have hPsiSymm : ∀ x : CP (m + 1), Psi.symm x = x :=
    fun x => congrFun (Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm PhiD (CP (m + 1))) x
  haveI := PhiD.isManifold_chartedSpaceComp (CP (m + 1))
  have hjEmbNat : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
      (Projectivization.map f hf) :=
    Projectivization.isSmoothEmbedding_map f hf (by simp)
  have hjEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ)
      𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (⇑j : (CP m) → (CP (m + 1))) := by
    have hfun : (⇑Psi.symm ∘ Projectivization.map f hf) = (⇑j : (CP m) → (CP (m + 1))) :=
      funext fun x => by
        show Psi.symm (Projectivization.map f hf x) = Projectivization.map f hf x
        rw [hPsiSymm]
    rw [← hfun]
    exact Psi.symm.isSmoothEmbedding_comp (by simp) hjEmbNat
  let iEmb := TauCeti.SmoothEmbedding.ofTransverseSection hm' hsm' hsurj' hE'
  have hgEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin ((2 * (m + 1)) - (1 + 1)) → ℝ)
      𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (iEmb : ↥{x : CP (m + 1) | s x = 0} → CP (m + 1)) :=
    iEmb.isSmoothEmbedding
  have hcoe : ∀ z : ↥{x : CP (m + 1) | s x = 0}, iEmb z = (z : CP (m + 1)) :=
    fun z => congrFun (TauCeti.SmoothEmbedding.coe_ofTransverseSection hm' hsm' hsurj' hE') z
  have hrange : Set.range (⇑j : (CP m) → (CP (m + 1))) =
      Set.range (iEmb : ↥{x : CP (m + 1) | s x = 0} → CP (m + 1)) := by
    rw [← hrange_goal]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, hcoe ⟨x, hx⟩⟩
    · rintro ⟨z, hz⟩
      rw [hcoe z] at hz
      rw [← hz]
      exact z.property
  obtain ⟨eDiff, heDiff⟩ :=
    Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq hjEmb hgEmb hrange
  refine ⟨eDiff, fun x => ?_⟩
  exact (hcoe (eDiff x)).symm.trans (heDiff x)

end HodgeAtoms
