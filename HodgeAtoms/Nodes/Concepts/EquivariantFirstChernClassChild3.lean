module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Algebra.Module.Equiv.SpanSingleton
public import Mathlib.RingTheory.Complex
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle

/-!
# Complex-coefficient complex-orientation Thom class of a complex line bundle

Every complex line bundle with model fibre `ℂ` over an arbitrary topological space has a unique
Thom class with complex coefficients whose restriction to every fibre, along every complex-linear
trivialization, is the image in complex coefficients of the integral complex-orientation
generator of `(ℂ, ℂ ∖ {0})` (orientation given by the real basis `(1, i)`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Bundle Set Module
open scoped Bundle

namespace HodgeAtoms

/-- Every complex line bundle `E → B` with model fibre `ℂ` over any topological space, given by a
vector bundle core `Z` with complex-linear transition maps, has a unique Thom class
`u ∈ H²(E, E₀; ℂ)` of its underlying real bundle on `TauCeti.thomPair` whose restriction to each
fibre `E_b`, along every chart `E_b ≅ ℂ` of `Z` (complex-linear), is the complex-orientation generator of
`H²(ℂ, ℂ ∖ {0}; ℂ)` (the image of the positive integral generator for the orientation `(1, i)`,
i.e. `Complex.basisOneI`). -/
@[blueprint "change.cc149b25b1853418b2177545"]
lemma complexCoeffOrientationThomClass_exists_unique
    {B ι : Type} [TopologicalSpace B] (Z : VectorBundleCore ℂ B ℂ ι) :
    ∃! u : (TauCeti.thomPair ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ),
      TauCeti.IsThomClass ℂ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber u ∧
        ∀ (i : ι) (b : B) (hb : b ∈ Z.baseSet i),
          TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber b)
            (Module.finrank ℝ ℂ) u =
            TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap
                (TopCat.ofHom
                  ((((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).localTriv i
                    ).continuousLinearEquivAt ℝ b hb).toHomeomorph.toContinuousMap :
                    C((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).Fiber b, ℂ)))
                (fun x hx => by
                  rw [mem_compl_iff, mem_singleton_iff] at hx ⊢
                  exact (ContinuousLinearEquiv.map_eq_zero_iff
                    (((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z).localTriv i
                    ).continuousLinearEquivAt ℝ b hb)).not.mpr hx))
              (Module.finrank ℝ ℂ)
              (let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
                  ContinuousLinearEquiv.ofFinrankEq
                    (Complex.finrank_real_complex.trans
                      (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
                let bE : Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
                  (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
                let d : ℝ :=
                  Matrix.det (LinearMap.toMatrix Complex.basisOneI bE L.toLinearEquiv.toLinearMap)
                let s : ℂ := if 0 < d then 1 else -1
                s •
                  (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
                    (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).symm (1 : ℂ)) := by
  classical
  let Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Z
  let ω : Orientation ℝ ℂ (Fin 2) := Complex.basisOneI.orientation
  have hι : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  -- Every chart is complex-linear, so has positive real determinant and preserves `ω`.
  have hread : ∀ (i : ι) (b : B) (hb : b ∈ (Zr.localTriv i).baseSet),
      (Zr.localTriv i).mapOrientation (Fin 2) hb
        (show Orientation ℝ (Zr.Fiber b) (Fin 2) from ω) = ω := by
    intro i b hb
    rw [Bundle.Trivialization.mapOrientation_apply]
    let f : ℂ ≃ₗ[ℝ] ℂ := (Zr.localTriv i).linearEquivAt ℝ b hb
    have hf : ∀ v, f v = Z.coordChange (Z.indexAt b) i b v := fun v => rfl
    have hfc : (f : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (f 1) := by
      refine LinearMap.ext fun v => ?_
      change f v = f 1 * v
      rw [hf, hf]
      have h := (Z.coordChange (Z.indexAt b) i b).map_smul v (1 : ℂ)
      simpa [mul_comm] using h
    have hc : f 1 ≠ 0 := f.map_ne_zero_iff.2 one_ne_zero
    refine (Orientation.map_eq_iff_det_pos ω f hι).2 ?_
    rw [hfc, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hc
  let o : TauCeti.VectorBundleOrientation ℂ Zr.Fiber (Fin 2) :=
    ⟨fun _ => ω, fun b => Filter.Eventually.of_forall fun x hx =>
      (hread _ x hx).trans (hread _ b (FiberBundle.mem_baseSet_trivializationAt' b)).symm⟩
  have key : ∀ G : (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ),
      Submodule.span ℂ {G} = ⊤ →
      ∃! u : (TauCeti.thomPair ℂ Zr.Fiber).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ),
        TauCeti.IsThomClass ℂ Zr.Fiber u ∧
          ∀ (i : ι) (b : B) (hb : b ∈ Z.baseSet i),
            TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ Zr.Fiber b)
              (Module.finrank ℝ ℂ) u =
              TopPair.singularCohomologyMap
                (TopPair.ofSubsetMap
                  (TopCat.ofHom
                    (((Zr.localTriv i).continuousLinearEquivAt ℝ b hb).toHomeomorph.toContinuousMap :
                      C(Zr.Fiber b, ℂ)))
                  (fun x hx => by
                    rw [mem_compl_iff, mem_singleton_iff] at hx ⊢
                    exact (ContinuousLinearEquiv.map_eq_zero_iff
                      ((Zr.localTriv i).continuousLinearEquivAt ℝ b hb)).not.mpr hx))
                (Module.finrank ℝ ℂ) G := by
    intro G hG
    have hrestrict : ∀ (i : ι) (b : B) (hb : b ∈ Z.baseSet i),
        TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap ℂ Zr.Fiber b)
            (Module.finrank ℝ ℂ) (o.thomClassOfModel hι ω G) =
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap
              (TopCat.ofHom
                (((Zr.localTriv i).continuousLinearEquivAt ℝ b hb).toHomeomorph.toContinuousMap :
                  C(Zr.Fiber b, ℂ)))
              (fun x hx => by
                rw [mem_compl_iff, mem_singleton_iff] at hx ⊢
                exact (ContinuousLinearEquiv.map_eq_zero_iff
                  ((Zr.localTriv i).continuousLinearEquivAt ℝ b hb)).not.mpr hx))
            (Module.finrank ℝ ℂ) G := fun i b hb => by
      have h := o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
        (hι := hι) (ω := ω) (g := G) (Zr.localTriv i) hb (hread i b hb)
      rw [ContinuousLinearEquiv.complZeroPairIso_hom] at h
      exact h
    refine ⟨o.thomClassOfModel hι ω G,
      ⟨o.isThomClass_thomClassOfModel hι ω hG, fun i b hb => ?_⟩, ?_⟩
    · exact hrestrict i b hb
    · rintro v ⟨-, hv⟩
      refine TauCeti.singularCohomology_thomPair_ext fun b => ?_
      have hb : b ∈ Z.baseSet (Z.indexAt b) := Z.mem_baseSet_at b
      exact (hv _ b hb).trans (hrestrict _ b hb).symm
  have hgen : ∀ s : ℂ, s ≠ 0 → Submodule.span ℂ {s •
      (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ))).symm (1 : ℂ)} = ⊤ := by
    intro s hs
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs)]
    exact (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
      (OpenPartialHomeomorph.refl ℂ)
      (Set.mem_univ (0 : ℂ))).symm.span_singleton_apply_eq_top_iff.2 Ideal.span_singleton_one
  refine key _ (hgen _ ?_)
  split_ifs <;> norm_num

end HodgeAtoms
