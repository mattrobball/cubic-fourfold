module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.tangent_kernel_manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.complex_cokernel_orientation

public section

open Manifold Bundle Module Set TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- `map_cokerOfExact_complexOrientation_of_surjective` for normed complex vector spaces. -/
private theorem map_cokerOfExact_complexOrientation_of_surjective_normed {E V W C : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [AddCommGroup C] [Module ℝ C] [Module.Finite ℝ C]
    {f : E →ₗ[ℝ] V} {g : V →ₗ[ℝ] C}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (fc : E →ₗ[ℂ] V) (hfc : ∀ x, f x = fc x)
    (F : V →ₗ[ℂ] W) (ψ : C ≃ₗ[ℝ] W) (hψ : ∀ v, ψ (g v) = F v) {m n : ℕ}
    (hm : 2 * finrank ℂ E = m) (hV : 2 * finrank ℂ V = m + n) (hE : finrank ℝ E = m)
    (hC : finrank ℝ C = n) (hW : 2 * finrank ℂ W = n) :
    Orientation.map (Fin n) ψ (Orientation.cokerOfExact hf hfg hg
        (Orientation.reindex ℝ E (finCongr hm) (complexOrientation E))
        (Orientation.reindex ℝ V (finCongr hV) (complexOrientation V)) hE hC) =
      Orientation.reindex ℝ W (finCongr hW) (complexOrientation W) :=
  map_cokerOfExact_complexOrientation_of_surjective hf hfg hg fc hfc F ψ hψ hm hV hE hC hW

variable {c : ℕ} {N X : Type}
  [TopologicalSpace N] [ChartedSpace (Fin c → ℂ) N]
  [TopologicalSpace X] [ChartedSpace (Fin (c + 1) → ℂ) X]
  {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, IsScalarTower ℝ ℂ (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]

omit [∀ x, IsScalarTower ℝ ℂ (L x)] [VectorBundle ℂ ℂ L] in
/-- The coordinate of a section of a complex line bundle in the preferred trivialization at a zero
reads its real linearization as the complex derivative of the coordinate. -/
theorem trivializationAt_sectionLinearization_apply {s : ∀ x, L x} {x : X}
    (hs : MDifferentiableAt 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x) (h0 : s x = 0)
    (v : Fin (c + 1) → ℂ) :
    (trivializationAt ℂ L x ⟨x, (sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ)
      (_root_.id : X → X) s x : (Fin (c + 1) → ℂ) →L[ℝ] L x) v⟩).2 =
      (mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
        (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x : (Fin (c + 1) → ℂ) →L[ℂ] ℂ) v := by
  have hr : MDifferentiableAt 𝓘(ℝ, Fin (c + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x := by
    simpa only [modelWithCornersSelf_restrictScalars] using hs.restrictScalars ℝ
  refine (snd_trivialization_sectionLinearization_apply (I := 𝓘(ℝ, Fin (c + 1) → ℂ))
    (b := (_root_.id : X → X)) (s := s) continuousAt_id
    (FiberBundle.mem_baseSet_trivializationAt' x) hr h0 v).trans ?_
  exact MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) hs v

/-- At a zero where the coordinate of a section of a complex line bundle has nonzero complex
derivative, the real linearization of the section is surjective. -/
theorem sectionLinearization_surjective_of_mfderiv_ne_zero {s : ∀ x, L x} {x : X}
    (hs : MDifferentiableAt 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x) (h0 : s x = 0)
    (hreg : mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x ≠ 0) :
    Function.Surjective (sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ)
      (_root_.id : X → X) s x) := by
  intro w
  set D : (Fin (c + 1) → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
    (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x
  have hD : Function.Surjective D.toLinearMap :=
    LinearMap.surjective_of_ne_zero fun h ↦ hreg (ContinuousLinearMap.coe_injective h)
  let e := (trivializationAt ℂ L x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  obtain ⟨v, hv⟩ := hD (e w)
  refine ⟨v, e.injective ?_⟩
  exact (trivializationAt_sectionLinearization_apply hs h0 v).trans hv

/-- **The normal space of a zero set.** Let `f : N → X` be the underlying real embedding of a complex
submanifold of codimension one, on which a section `s` of a complex line bundle `L` vanishes, and let
the coordinate of `s` have nonzero complex derivative at `f p`. Then the linearization of `s` at
`f p` induces a real isomorphism from the normal space of `f` at `p` to the fibre of `L`, which
carries the normal orientation given by complex orientations to the complex orientation. -/
theorem exists_normalSpace_equiv_fibre
    [IsManifold 𝓘(ℂ, Fin c → ℂ) 1 N] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) 1 X]
    [IsManifold 𝓘(ℝ, Fin c → ℂ) ∞ N] [IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ X]
    (f : SmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ N X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ (Fin (c + 1) → ℂ) - finrank ℝ (Fin c → ℂ))
    {s : ∀ x, L x} (p : N)
    (hf : MDifferentiableAt 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) f p)
    (hs : MDifferentiableAt 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L (f p) ⟨y, s y⟩).2) (f p)) (hzero : ∀ q, s (f q) = 0)
    (hreg : mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L (f p) ⟨y, s y⟩).2) (f p) ≠ 0)
    (hX : 2 * finrank ℂ (Fin (c + 1) → ℂ) = 2 * c + finrank ℝ ℂ)
    (hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c) (hL : 2 * finrank ℂ ℂ = finrank ℝ ℂ) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ χ : f.isImmersion.NormalSpace p hn ≃L[ℝ] L (f p),
      (∀ v : Fin (c + 1) → ℂ, χ (f.isImmersion.normalClassL p hn v) =
        (sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) (_root_.id : X → X) s (f p) :
          (Fin (c + 1) → ℂ) →L[ℝ] L (f p)) v) ∧
      Orientation.map (Fin (finrank ℝ ℂ)) χ.toLinearEquiv
        (f.normalOrientation hn hdim
          ((complexManifoldOrientation (Fin (c + 1) → ℂ) X).reindex (finCongr hX))
          ((complexManifoldOrientation (Fin c → ℂ) N).reindex (finCongr hN)) p) =
        VectorBundleOrientation.reindex (finCongr hL) (VectorBundleOrientation.complex ℂ L)
          (f p) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set D : (Fin (c + 1) → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
    (fun y ↦ (trivializationAt ℂ L (f p) ⟨y, s y⟩).2) (f p) with hD
  let e := (trivializationAt ℂ L (f p)).continuousLinearEquivAt ℝ (f p)
    (FiberBundle.mem_baseSet_trivializationAt' (f p))
  have heD (v : Fin (c + 1) → ℂ) : e ((sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ)
      (_root_.id : X → X) s (f p) : (Fin (c + 1) → ℂ) →L[ℝ] L (f p)) v) = D v :=
    trivializationAt_sectionLinearization_apply hs (hzero p) v
  have hsR : MDifferentiableAt 𝓘(ℝ, Fin (c + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun y ↦ (trivializationAt ℂ L (f p) ⟨y, s y⟩).2) (f p) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hs.restrictScalars ℝ
  have hker (v : Fin (c + 1) → ℂ) : f.isImmersion.normalClass p hn v = 0 ↔ D v = 0 := by
    have hrange := mfderivRangeEqKerSectionLinearization (n := c) (m := c + 1) rfl
      (i := f) (b := (_root_.id : X → X)) (s := s) (z := p) continuous_id
      ((f.isImmersion.isDiffImmersionAt hn p).mdifferentiableAt) hsR hzero
      (f.isImmersion.mfderiv_injective hn p)
      (sectionLinearization_surjective_of_mfderiv_ne_zero hs (hzero p) hreg)
    refine (f.isImmersion.normalClass_eq_zero_iff p hn v).trans ?_
    refine (f.isImmersion.mem_tangentRange_iff p hn v).trans ?_
    refine (Iff.of_eq (congrArg (fun S : Submodule ℝ (Fin (c + 1) → ℂ) ↦ v ∈ S) hrange)).trans ?_
    rw [← heD v, e.map_eq_zero_iff]
    exact Iff.rfl
  have hdimN : finrank ℝ (f.isImmersion.NormalSpace p hn) = finrank ℝ ℂ :=
    f.finrank_normalSpace_eq hn hdim p
  let χ₀ : f.isImmersion.NormalSpace p hn ≃L[ℝ] ℂ :=
    f.isImmersion.normalSpaceEquivOfKer p hn (D.restrictScalars ℝ)
      (fun v ↦ (hker v).symm.trans (f.isImmersion.normalClass_eq_zero_iff p hn v))
      hdimN
  have hχ₀ (v : Fin (c + 1) → ℂ) : χ₀ (f.isImmersion.normalClass p hn v) = D v :=
    f.isImmersion.normalSpaceEquivOfKer_normalClass p hn _ _ _ v
  refine ⟨χ₀.trans e.symm, fun v ↦ ?_, ?_⟩
  · refine (congrArg (fun w ↦ e.symm (χ₀ w))
      (f.isImmersion.normalClassL_apply p hn v)).trans ?_
    exact (congrArg e.symm (hχ₀ v)).trans (e.symm_apply_eq.2 (heD v).symm)
  · have hE₀ : finrank ℝ (TangentSpace 𝓘(ℝ, Fin c → ℂ) p) = 2 * c :=
      (finrank_real_eq_two_mul_finrank_complex (V := Fin c → ℂ)).trans hN
    have h1 : Orientation.map (Fin (finrank ℝ ℂ)) χ₀.toLinearEquiv
        (f.normalOrientation hn hdim
          ((complexManifoldOrientation (Fin (c + 1) → ℂ) X).reindex (finCongr hX))
          ((complexManifoldOrientation (Fin c → ℂ) N).reindex (finCongr hN)) p) =
        Orientation.reindex ℝ ℂ (finCongr hL) (complexOrientation ℂ) := by
      rw [f.normalOrientation_apply hn hdim _ _ p hE₀ hdimN,
        orientationAt_reindex_complexManifoldOrientation,
        orientationAt_reindex_complexManifoldOrientation]
      exact map_cokerOfExact_complexOrientation_of_surjective_normed (E := Fin c → ℂ)
        (V := Fin (c + 1) → ℂ) (W := ℂ) _ _ _
        (mfderiv 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) f p :
          (Fin c → ℂ) →L[ℂ] (Fin (c + 1) → ℂ)).toLinearMap
        (fun x ↦ MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ)
          hf x) D.toLinearMap χ₀.toLinearEquiv hχ₀ hN hX hE₀ hdimN hL
    have h2 : Orientation.map (Fin (finrank ℝ ℂ)) e.toLinearEquiv
        (VectorBundleOrientation.reindex (finCongr hL) (VectorBundleOrientation.complex ℂ L)
          (f p)) = Orientation.reindex ℝ ℂ (finCongr hL) (complexOrientation ℂ) :=
      (congrArg (fun E ↦ Orientation.map (Fin (finrank ℝ ℂ)) E _)
        (LinearEquiv.ext fun _ ↦ rfl)).trans
      ((Trivialization.mapOrientation_apply (trivializationAt ℂ L (f p))
        (FiberBundle.mem_baseSet_trivializationAt' (f p)) _).symm.trans
      (VectorBundleOrientation.mapOrientation_reindex_complex ℂ L (finCongr hL)
        (trivializationAt ℂ L (f p)) (FiberBundle.mem_baseSet_trivializationAt' (f p))))
    have h3 : (χ₀.trans e.symm).toLinearEquiv = χ₀.toLinearEquiv.trans e.toLinearEquiv.symm := rfl
    rw [h3, Orientation.map_trans, h1, ← h2]
    exact (Orientation.map (Fin (finrank ℝ ℂ)) e.toLinearEquiv).symm_apply_apply _

end HodgeAtoms
