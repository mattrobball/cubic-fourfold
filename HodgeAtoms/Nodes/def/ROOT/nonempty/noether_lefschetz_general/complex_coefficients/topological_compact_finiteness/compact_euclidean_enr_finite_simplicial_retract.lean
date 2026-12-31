module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.LocallyContractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.polyhedral_enclosure.fine_triangulation
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import Mathlib.Analysis.Normed.Affine.Convex

public section

open Filter
open Set
open scoped Topology Pointwise

universe u

/-- A compact locally contractible subset of finite-dimensional Euclidean space is a
retract of a finite geometric simplicial complex. -/
@[blueprint "compact_euclidean_enr_finite_simplicial_retract"]
theorem HodgeAtoms.exists_finiteSimplicialRetract_compactLocallyContractible
    {n : ℕ} (A : Set (ULift.{u} (EuclideanSpace ℝ (Fin n))))
    (hA : IsCompact A) (hLC : LocallyContractibleSpace A) :
    ∃ m : ℕ,
      ∃ K : Geometry.SimplicialComplex ℝ (ULift.{u} (EuclideanSpace ℝ (Fin m))),
        K.faces.Finite ∧
          ∃ i : A → K.space, Continuous i ∧
            ∃ r : K.space → A, Continuous r ∧ r ∘ i = id := by
  classical
  -- The same set downstairs in Euclidean space.
  set A₀ : Set (EuclideanSpace ℝ (Fin n)) := ULift.down '' A with hA₀def
  have hcompA₀ : IsCompact A₀ := hA.image continuous_uliftDown
  -- Local contractibility transported from A to A₀.
  have hLC₀ : LocallyContractibleSpace A₀ := by
    -- The homeomorphism between the two subtypes induced by `ULift.down`.
    let φ : A ≃ₜ A₀ :=
      { toFun := fun a => ⟨a.1.down, ⟨a.1, a.2, rfl⟩⟩
        invFun := fun b => ⟨ULift.up b.1, by
          obtain ⟨a, ha, hba⟩ := b.2
          rwa [← hba, ULift.up_down]⟩
        left_inv := fun a => by
          apply Subtype.ext
          exact ULift.up_down a.1
        right_inv := fun b => by
          apply Subtype.ext
          exact ULift.down_up.{0, u} b.1
        continuous_toFun :=
          Continuous.subtype_mk (continuous_uliftDown.comp continuous_subtypeVal)
            (fun a => ⟨a.1, a.2, rfl⟩)
        continuous_invFun := Continuous.subtype_mk (continuous_uliftUp.comp continuous_subtypeVal)
          (fun b => by
            show ULift.up b.1 ∈ A
            obtain ⟨a, ha, hba⟩ := b.2
            rwa [← hba, ULift.up_down]) }
    intro x₀ U₀ hU₀
    have hmem : φ ⁻¹' U₀ ∈ 𝓝 (φ.symm x₀) := by
      have h := φ.continuous.continuousAt.preimage_mem_nhds
        ((φ.apply_symm_apply x₀).symm ▸ hU₀)
      exact h
    obtain ⟨V, hVU, hVmem, hnull⟩ := hLC (φ.symm x₀) (φ ⁻¹' U₀) hmem
    have hV₀sub : φ '' V ⊆ U₀ :=
      Set.Subset.trans (Set.image_mono hVU) (Set.image_preimage_subset φ U₀)
    have hV₀mem : φ '' V ∈ 𝓝 x₀ := by
      have heq : (φ '' V : Set A₀) = φ.symm ⁻¹' V := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rwa [φ.symm_apply_apply]
        · intro h
          exact ⟨φ.symm x, h, by rw [φ.apply_symm_apply]⟩
      rw [heq]
      exact φ.symm.continuous.continuousAt.preimage_mem_nhds hVmem
    refine ⟨φ '' V, hV₀sub, hV₀mem, ?_⟩
    obtain ⟨y₀, hy₀⟩ := hnull
    -- The two restricted homeomorphisms on the neighbourhood subtypes.
    let f₁ : C(φ '' V, V) :=
      ⟨fun y => ⟨φ.symm y.1, by
        obtain ⟨z, hz, hzy⟩ := y.2
        rwa [← hzy, φ.symm_apply_apply]⟩,
      Continuous.subtype_mk (φ.symm.continuous.comp continuous_subtypeVal) (fun y => by
        show φ.symm y.1 ∈ V
        obtain ⟨z, hz, hzy⟩ := y.2
        rwa [← hzy, φ.symm_apply_apply])⟩
    let f₂ : C(φ ⁻¹' U₀, U₀) :=
      ⟨fun w => ⟨φ w.1, w.2⟩,
      Continuous.subtype_mk (φ.continuous.comp continuous_subtypeVal) (fun w => w.2)⟩
    have e1 : ContinuousMap.inclusion hV₀sub = f₂.comp ((ContinuousMap.inclusion hVU).comp f₁) := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      exact (φ.apply_symm_apply z.1).symm
    have e2 : f₂.comp ((ContinuousMap.const _ y₀).comp f₁) =
        ContinuousMap.const _ ⟨φ y₀.1, y₀.2⟩ := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      rfl
    have h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl f₂)
      (ContinuousMap.Homotopic.comp hy₀ (ContinuousMap.Homotopic.refl f₁))
    rw [e2] at h
    rw [e1]
    exact ⟨⟨φ y₀.1, y₀.2⟩, h⟩
  obtain ⟨U₀, hU₀open, hA₀subU₀, q₀, hq₀cont, hq₀fix⟩ :=
    HodgeAtoms.compact_locallyContractible_neighborhoodRetract n A₀ hcompA₀ hLC₀
  -- Finite polyhedral enclosure of A₀ inside U₀.
  have hpoly : ∃ K₀ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K₀.faces.Finite ∧ A₀ ⊆ K₀.space ∧ K₀.space ⊆ U₀ := by
    obtain ⟨ε, hε, hthick⟩ := hcompA₀.exists_thickening_subset_open hU₀open hA₀subU₀
    -- A simplex containing the bounded set `A₀` (inlined).
    have hcontain : ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
        AffineIndependent ℝ v ∧ A₀ ⊆ convexHull ℝ (Set.range v) := by
      obtain ⟨b, hb, _⟩ :
          ∃ b : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)),
            (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range b)) ∧
              convexHull ℝ (Set.range b) ⊆ Set.univ := by
        have h := exists_mem_interior_convexHull_affineBasis
          (s := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (x := 0) Filter.univ_mem
        rw [finrank_euclideanSpace_fin] at h
        exact h
      obtain ⟨r, hr, hrA⟩ :=
        ((NormedSpace.isVonNBounded_of_isBounded ℝ hcompA₀.isBounded)
          (mem_interior_iff_mem_nhds.mp hb)).exists_pos
      let d : AffineBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n)) :=
        Units.mk0 r hr.ne' • b
      refine ⟨d, d.ind, ?_⟩
      simpa [d, Pi.smul_def, range_smul, convexHull_smul] using
        hrA r (by simp [Real.norm_eq_abs, abs_of_pos hr])
    obtain ⟨v, hvInd, hvA⟩ := hcontain
    obtain ⟨T, hTfin, hTspace, hdiam⟩ :=
      HodgeAtoms.exists_fine_triangulation n v hvInd ε hε
    have hAT : A₀ ⊆ T.space := hTspace ▸ hvA
    -- The subcomplex of simplices meeting `A₀` (inlined).
    classical
    let F : Set (Finset (EuclideanSpace ℝ (Fin n))) :=
      {τ | τ ∈ T.faces ∧ ∃ σ ∈ T.faces, τ ⊆ σ ∧
        (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin n))) ∩ A₀).Nonempty}
    let K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) :=
      { faces := F
        indep := fun hs => T.indep hs.1
        isRelLowerSet_faces := fun τ hτ =>
          ⟨T.nonempty_of_mem_faces hτ.1, fun ρ hρτ hρ =>
            ⟨T.down_closed hτ.1 hρτ hρ, hτ.2.choose, hτ.2.choose_spec.1,
              hρτ.trans hτ.2.choose_spec.2.1, hτ.2.choose_spec.2.2⟩⟩
        inter_subset_convexHull := fun hs ht => T.inter_subset_convexHull hs.1 ht.1 }
    refine ⟨K, hTfin.subset fun τ hτ => hτ.1, ?_, ?_⟩
    · intro a ha
      obtain ⟨σ, hσ, haσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hAT ha)
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨σ, ⟨hσ, σ, hσ, Finset.Subset.refl σ, a, haσ, ha⟩, haσ⟩
    · refine Set.Subset.trans ?_ hthick
      intro x hx
      rw [Metric.mem_thickening_iff]
      obtain ⟨τ, ⟨hτ, σ, hσ, hτσ, a, haσ, haA⟩, hxτ⟩ :=
        Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact ⟨a, haA, lt_of_le_of_lt
        (Metric.dist_le_diam_of_mem (Set.Finite.isCompact_convexHull ℝ σ.finite_toSet).isBounded
          (convexHull_mono (by exact_mod_cast hτσ) hxτ) haσ) (hdiam σ hσ)⟩
  obtain ⟨K₀, hK₀fin, hA₀K₀, hK₀U₀⟩ := hpoly
  -- Lift the complex to the lifted Euclidean space.
  have hInj : Set.InjOn ULift.up K₀.space := ULift.up_injective.injOn
  have haff : ∀ s ∈ K₀.faces,
      ∃ g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ULift.{u} (EuclideanSpace ℝ (Fin n)),
        Set.EqOn ULift.up g (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro s hs
    refine ⟨ContinuousLinearEquiv.ulift.symm.toLinearEquiv.toLinearMap.toAffineMap, ?_⟩
    intro x _
    rfl
  have hKspace : (K₀.map ULift.up hInj haff).space = ULift.up '' K₀.space :=
    Geometry.SimplicialComplex.space_map
  have hAinK : A ⊆ (K₀.map ULift.up hInj haff).space := by
    intro a ha
    rw [hKspace]
    exact ⟨a.down, hA₀K₀ ⟨a, ha, rfl⟩, ULift.up_down a⟩
  have hKU : ∀ x : (K₀.map ULift.up hInj haff).space, x.1.down ∈ U₀ := by
    intro x
    have hx : x.1 ∈ ULift.up '' K₀.space := hKspace ▸ x.2
    obtain ⟨y, hy, hxy⟩ := hx
    rw [← hxy, ULift.down_up]
    exact hK₀U₀ hy
  have hfin : (K₀.map ULift.up hInj haff).faces.Finite := by
    apply Set.Finite.subset (hK₀fin.image (fun s => s.image ULift.up))
    intro t ht
    obtain ⟨s, hs, hst⟩ := Geometry.SimplicialComplex.mem_map_faces.mp ht
    exact ⟨s, hs, Finset.coe_injective (by simpa [Finset.coe_image] using hst)⟩
  have hmemA : ∀ x : (K₀.map ULift.up hInj haff).space,
      ULift.up (q₀ ⟨x.1.down, hKU x⟩).1 ∈ A := by
    intro x
    obtain ⟨a, ha, hdown⟩ := (q₀ ⟨x.1.down, hKU x⟩).2
    rw [← hdown, ULift.up_down]
    exact ha
  refine ⟨n, K₀.map ULift.up hInj haff, hfin,
    fun a => ⟨a.1, hAinK a.2⟩, ?_, fun x => ⟨ULift.up (q₀ ⟨x.1.down, hKU x⟩).1, hmemA x⟩,
    ?_, ?_⟩
  · exact Continuous.subtype_mk continuous_subtypeVal (fun a => hAinK a.2)
  · refine Continuous.subtype_mk ?_ (fun x => hmemA x)
    exact continuous_uliftUp.comp
      (continuous_subtypeVal.comp
        (hq₀cont.comp
          (Continuous.subtype_mk (continuous_uliftDown.comp continuous_subtypeVal)
            (fun x => hKU x))))
  · funext a
    apply Subtype.ext
    show ULift.up (q₀ ⟨a.1.down, hKU ⟨a.1, hAinK a.2⟩⟩).1 = a.1
    have hfix := hq₀fix ⟨a.1.down, show a.1.down ∈ A₀ from ⟨a.1, a.2, rfl⟩⟩
    rw [show (q₀ ⟨a.1.down, hKU ⟨a.1, hAinK a.2⟩⟩).1 = a.1.down from
      congrArg Subtype.val hfix]
