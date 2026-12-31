module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Calculus.ContDiff.Shear
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.Immersion.Graph

public section

open scoped Manifold ContDiff

/-- A topological embedding that is locally a holomorphic graph in supplied manifold charts
is a smooth embedding. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_smooth_embedding"]
theorem smoothAssembly_smoothEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin 4 → ℂ) X] [ChartedSpace (Fin 5 → ℂ) Y]
    (f : X → Y)
    (hManX : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω X)
    (hManY : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω Y)
    (hEmbed : Topology.IsEmbedding f)
    (hGraph : ∀ x : X,
      ∃ (cX : OpenPartialHomeomorph X (Fin 4 → ℂ))
        (cY : OpenPartialHomeomorph Y (Fin 5 → ℂ))
        (s : (Fin 4 ⊕ Fin 1) ≃ Fin 5)
        (g : (Fin 4 → ℂ) → (Fin 1 → ℂ)),
        cX ∈ atlas (Fin 4 → ℂ) X ∧ cY ∈ atlas (Fin 5 → ℂ) Y ∧
        x ∈ cX.source ∧ f x ∈ cY.source ∧
        DifferentiableOn ℂ g cX.target ∧
        ∀ z ∈ cX.target, ∀ t : Fin 4 ⊕ Fin 1,
          cY (f (cX.symm z)) (s t) = Sum.elim z (g z) t) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω f := by
  letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω X := hManX
  letI : IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω Y := hManY
  refine ⟨?_, hEmbed⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := Fin 1 → ℂ)
  intro x
  obtain ⟨cX, cY, s, g, hcX, hcY, hxX, hxY, hgdiff, hgraph⟩ := hGraph x
  -- The linear equivalence `(Fin 4 → ℂ) × (Fin 1 → ℂ) ≃L[ℂ] (Fin 5 → ℂ)` from `s`.
  let A : ((Fin 4 → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun p j => Sum.elim p.1 p.2 (s.symm j)
      invFun := fun q => (fun i => q (s (Sum.inl i)), fun j => q (s (Sum.inr j)))
      left_inv := fun p => by
        ext1
        · funext i; simp
        · funext i; simp
      right_inv := fun q => by
        funext j
        rcases h : s.symm j with i | i
        · have hj : s (Sum.inl i) = j := by rw [← h]; simp
          simp [h, hj]
        · have hj : s (Sum.inr i) = j := by rw [← h]; simp
          simp [h, hj]
      map_add' := fun p q => by
        funext j
        rcases h : s.symm j with i | i <;> simp [h, Pi.add_apply]
      map_smul' := fun c p => by
        funext j
        rcases h : s.symm j with i | i <;> simp [h, Pi.smul_apply]
      continuous_toFun := by
        apply continuous_pi
        intro j
        rcases h : s.symm j with i | i
        · simp only [Sum.elim_inl]
          exact (continuous_apply i).comp continuous_fst
        · simp only [Sum.elim_inr]
          exact (continuous_apply i).comp continuous_snd
      continuous_invFun := by fun_prop }
  have hAapply : ∀ (p : (Fin 4 → ℂ) × (Fin 1 → ℂ)) (j : Fin 5),
      A p j = Sum.elim p.1 p.2 (s.symm j) := fun p j => rfl
  have hkey : ∀ z ∈ cX.target, cY (f (cX.symm z)) = A (z, g z) := by
    intro z hz
    funext j
    have h := hgraph z hz (s.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [hAapply]
    exact h
  have hg : ContDiffOn ℂ ω g cX.target :=
    hgdiff.contDiffOn_of_finiteDimensional cX.open_target
  obtain ⟨Ψ, hΨ, hΨinv, hΨsrc, hΨapp⟩ :=
    A.exists_contDiffOn_shear (0 : Fin 5 → ℂ) cX.open_target hg
  let codChart : OpenPartialHomeomorph Y (Fin 5 → ℂ) := cY.trans Ψ
  have hcXmax : cX ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω X :=
    StructureGroupoid.subset_maximalAtlas _ hcX
  have hcYmax : cY ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω Y :=
    StructureGroupoid.subset_maximalAtlas _ hcY
  have hcodMax : codChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω Y := by
    refine codChart.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · show ContMDiffOn 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω (Ψ ∘ cY) codChart.source
      refine (contMDiffOn_iff_contDiffOn.mpr hΨ).comp
        ((contMDiffOn_of_mem_maximalAtlas hcYmax).mono ?_) ?_
      · intro y hy
        simp only [codChart, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
          Set.mem_preimage] at hy
        exact hy.1
      · intro y hy
        simp only [codChart, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff,
          Set.mem_preimage] at hy
        exact hy.2
    · show ContMDiffOn 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω (cY.symm ∘ Ψ.symm)
        codChart.symm.source
      refine (contMDiffOn_symm_of_mem_maximalAtlas hcYmax).comp
        ((contMDiffOn_iff_contDiffOn.mpr hΨinv).mono ?_) ?_
      · intro y hy
        simp [codChart] at hy
        exact hy.1
      · intro y hy
        simp [codChart] at hy
        exact hy.2
  have hfx : f x ∈ codChart.source := by
    have h1 : cY (f x) = A (cX x, g (cX x)) := by
      have h := hkey (cX x) (cX.map_source hxX)
      rwa [cX.left_inv hxX] at h
    refine ⟨hxY, ?_⟩
    simp only [OpenPartialHomeomorph.symm_symm, Set.mem_preimage]
    rw [h1]
    exact (hΨsrc _).mpr (by simpa using cX.map_source hxX)
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    hEmbed.continuous.continuousAt A cX codChart hxX hfx hcXmax hcodMax ?_
  intro z hz
  have hz' : z ∈ cX.target := by simpa using hz
  simp only [Function.comp_apply]
  have h1 : (codChart.extend 𝓘(ℂ, Fin 5 → ℂ)) (f ((cX.extend 𝓘(ℂ, Fin 4 → ℂ)).symm z))
      = Ψ (cY (f (cX.symm z))) := by
    simp [codChart]
  rw [h1, hkey z hz', hΨapp]
  simp
