module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.MFDeriv.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.complex_cokernel_orientation

public section

open Manifold Bundle Module Set TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E V E' V' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ V']
  {Z X Z' X' : Type} [TopologicalSpace Z] [ChartedSpace E Z] [TopologicalSpace X]
  [ChartedSpace V X] [TopologicalSpace Z'] [ChartedSpace E' Z'] [TopologicalSpace X']
  [ChartedSpace V' X']

/-- **The normal map of a complex transverse map.** Let `b : Z → X` and `j : Z' → X'` be complex
immersions with underlying real embeddings `eb` and `ej`, and let `f : X → X'` be complex
differentiable at `b p` and induce an isomorphism from the complex normal space of `b` at `p` to
that of `j` at `q`, where `f (b p) = j q`. Then `f` induces a real isomorphism of normal spaces of
`eb` and `ej`. -/
theorem exists_normalSpace_equiv
    [IsManifold 𝓘(ℝ, E) ∞ Z] [IsManifold 𝓘(ℝ, V) ∞ X] [IsManifold 𝓘(ℝ, E') ∞ Z']
    [IsManifold 𝓘(ℝ, V') ∞ X'] {f : X → X'} {b : Z → X} {j : Z' → X'}
    (hb : IsImmersion 𝓘(ℂ, E) 𝓘(ℂ, V) ω b) (hj : IsImmersion 𝓘(ℂ, E') 𝓘(ℂ, V') ω j)
    (h0 : (ω : ℕ∞ω) ≠ 0)
    (eb : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Z X) (ej : SmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, V') ∞ Z' X')
    (heb : ⇑eb = b) (hej : ⇑ej = j) (hn : (∞ : ℕ∞ω) ≠ 0) (p : Z) (q : Z')
    (hf : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, V') f (b p))
    (hcarry : (hb.tangentRange p h0 : Submodule ℂ V) ≤ (hj.tangentRange q h0 : Submodule ℂ V').comap
      (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') f (b p) : V →L[ℂ] V').toLinearMap)
    (hbij : Function.Bijective ((hb.tangentRange p h0 : Submodule ℂ V).mapQ
      (hj.tangentRange q h0 : Submodule ℂ V')
      (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') f (b p) : V →L[ℂ] V').toLinearMap hcarry)) :
    ∃ ψ : eb.isImmersion.NormalSpace p hn ≃L[ℝ] ej.isImmersion.NormalSpace q hn,
      ∀ v : V, ej.isImmersion.normalClassL q hn
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V') f (eb p) : V →L[ℝ] V') v) =
        ψ (eb.isImmersion.normalClassL p hn v) := by
  subst heb hej
  have hB (v : V) : v ∈ (hb.tangentRange p h0 : Submodule ℂ V) ↔
      eb.isImmersion.normalClass p hn v = 0 := by
    refine (hb.mem_tangentRange_iff p h0 v).trans (Iff.trans (exists_congr fun x ↦ ?_)
      ((eb.isImmersion.mem_tangentRange_iff p hn v).symm.trans
        (eb.isImmersion.normalClass_eq_zero_iff p hn v).symm))
    have h := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ)
      (hb.isDiffImmersionAt h0 p).mdifferentiableAt x
    exact ⟨fun hx ↦ h.trans hx, fun hx ↦ h.symm.trans hx⟩
  have hJ (v : V') : v ∈ (hj.tangentRange q h0 : Submodule ℂ V') ↔
      ej.isImmersion.normalClass q hn v = 0 := by
    refine (hj.mem_tangentRange_iff q h0 v).trans (Iff.trans (exists_congr fun x ↦ ?_)
      ((ej.isImmersion.mem_tangentRange_iff q hn v).symm.trans
        (ej.isImmersion.normalClass_eq_zero_iff q hn v).symm))
    have h := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ)
      (hj.isDiffImmersionAt h0 q).mdifferentiableAt x
    exact ⟨fun hx ↦ h.trans hx, fun hx ↦ h.symm.trans hx⟩
  have key : ∃ ψ : eb.isImmersion.NormalSpace p hn ≃ₗ[ℝ] ej.isImmersion.NormalSpace q hn,
      ∀ v, ψ (eb.isImmersion.normalClass p hn v) =
        ej.isImmersion.normalClass q hn
          ((mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') f (eb p) : V →L[ℂ] V').toLinearMap v) := by
    refine @exists_equiv_of_bijective_mapQ V V' _ _ _ _ _ ?_ _ _ _ ?_ _ _ _ _
      (hb.tangentRange p h0 : Submodule ℂ V)
      (hj.tangentRange q h0 : Submodule ℂ V') (eb.isImmersion.normalClass p hn)
      (eb.isImmersion.normalClass_surjective p hn) hB (ej.isImmersion.normalClass q hn)
      (ej.isImmersion.normalClass_surjective q hn) hJ
      (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') f (eb p) : V →L[ℂ] V').toLinearMap hcarry hbij
    all_goals exact IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨ψ, hψ⟩ := key
  refine ⟨ψ.toContinuousLinearEquiv, fun v ↦ ?_⟩
  have e1 := Manifold.IsImmersion.normalClassL_apply ej.isImmersion q hn
    ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V') f (eb p) : V →L[ℝ] V') v)
  have e2 := Manifold.IsImmersion.normalClassL_apply eb.isImmersion p hn v
  have e3 := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) hf v
  exact e1.trans ((congrArg (fun y ↦ ej.isImmersion.normalClass q hn y) e3).trans
    ((hψ v).symm.trans (congrArg (fun y ↦ ψ y) e2.symm)))

/-- **Normal orientations of complex submanifolds.** Let `f : X → X'` be complex differentiable
at `eb p`, for real embeddings `eb` and `ej` underlying complex differentiable maps, and induce the
real isomorphism `ψ` from the normal space of `eb` at `p` to that of `ej` at `q`. Then `ψ`
carries the normal orientation given by the complex orientations to the normal orientation given
by the complex orientations. -/
theorem map_normalOrientation_complex {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    [IsManifold 𝓘(ℂ, E) 1 Z] [IsManifold 𝓘(ℂ, V) 1 X] [IsManifold 𝓘(ℂ, E') 1 Z']
    [IsManifold 𝓘(ℂ, V') 1 X']
    [IsManifold 𝓘(ℝ, E) ∞ Z] [IsManifold 𝓘(ℝ, V) ∞ X] [IsManifold 𝓘(ℝ, E') ∞ Z']
    [IsManifold 𝓘(ℝ, V') ∞ X'] {f : X → X'}
    (eb : SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Z X) (ej : SmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, V') ∞ Z' X')
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hdim' : finrank ℝ P = finrank ℝ V' - finrank ℝ E') (p : Z) (q : Z')
    (hb : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, V) eb p) (hj : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, V') ej q)
    (hf : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, V') f (eb p))
    (ψ : eb.isImmersion.NormalSpace p hn ≃L[ℝ] ej.isImmersion.NormalSpace q hn)
    (hψ : ∀ v : V, ej.isImmersion.normalClassL q hn
          ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V') f (eb p) : V →L[ℝ] V') v) =
        ψ (eb.isImmersion.normalClassL p hn v))
    {m m' : ℕ} (hE : 2 * finrank ℂ E = m) (hV : 2 * finrank ℂ V = m + finrank ℝ P)
    (hE' : 2 * finrank ℂ E' = m') (hV' : 2 * finrank ℂ V' = m' + finrank ℝ P) :
    letI := eb.normalSpaceFiberBundle hn hdim
    letI := eb.normalSpaceVectorBundle hn hdim
    letI := ej.normalSpaceFiberBundle hn hdim'
    letI := ej.normalSpaceVectorBundle hn hdim'
    Orientation.map (Fin (finrank ℝ P)) ψ.toLinearEquiv
        (eb.normalOrientation hn hdim ((complexManifoldOrientation V X).reindex (finCongr hV))
          ((complexManifoldOrientation E Z).reindex (finCongr hE)) p) =
      ej.normalOrientation hn hdim' ((complexManifoldOrientation V' X').reindex (finCongr hV'))
        ((complexManifoldOrientation E' Z').reindex (finCongr hE')) q := by
  let := eb.normalSpaceFiberBundle hn hdim
  let := eb.normalSpaceVectorBundle hn hdim
  let := ej.normalSpaceFiberBundle hn hdim'
  let := ej.normalSpaceVectorBundle hn hdim'
  have hE₀ : finrank ℝ (TangentSpace 𝓘(ℝ, E) p) = m :=
    (finrank_real_eq_two_mul_finrank_complex (V := E)).trans hE
  have hE₀' : finrank ℝ (TangentSpace 𝓘(ℝ, E') q) = m' :=
    (finrank_real_eq_two_mul_finrank_complex (V := E')).trans hE'
  rw [eb.normalOrientation_apply hn hdim _ _ p hE₀ (eb.finrank_normalSpace_eq hn hdim p),
    ej.normalOrientation_apply hn hdim' _ _ q hE₀' (ej.finrank_normalSpace_eq hn hdim' q),
    orientationAt_reindex_complexManifoldOrientation,
    orientationAt_reindex_complexManifoldOrientation,
    orientationAt_reindex_complexManifoldOrientation,
    orientationAt_reindex_complexManifoldOrientation]
  refine @map_cokerOfExact_complexOrientation E V _ E' V' _
    _ _ _ (IsScalarTower.restrictScalars ℝ ℂ E) _ _
    _ _ _ (IsScalarTower.restrictScalars ℝ ℂ V) _ _
    _ _ _
    _ _ _ (IsScalarTower.restrictScalars ℝ ℂ E') _ _
    _ _ _ (IsScalarTower.restrictScalars ℝ ℂ V') _ _
    _ _ _
    _ _ _ _ _
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) eb p : E →L[ℂ] V).toLinearMap
    (fun x ↦ MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) hb x)
    _ _ _ _ _
    (mfderiv 𝓘(ℂ, E') 𝓘(ℂ, V') ej q : E' →L[ℂ] V').toLinearMap
    (fun x ↦ MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) hj x)
    (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V') f (eb p) : V →L[ℂ] V').toLinearMap ψ.toLinearEquiv
    (fun v ↦ ?_) _ _ _ hE hV hE₀ _ hE' hV' hE₀' _
  have e1 := Manifold.IsImmersion.normalClassL_apply ej.isImmersion q hn
    ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V') f (eb p) : V →L[ℝ] V') v)
  have e2 := Manifold.IsImmersion.normalClassL_apply eb.isImmersion p hn v
  have e3 := MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) hf v
  exact (congrArg (fun y ↦ ψ y) e2.symm).trans ((hψ v).symm.trans (e1.trans
    (congrArg (fun y ↦ ej.isImmersion.normalClass q hn y) e3)))

end HodgeAtoms
