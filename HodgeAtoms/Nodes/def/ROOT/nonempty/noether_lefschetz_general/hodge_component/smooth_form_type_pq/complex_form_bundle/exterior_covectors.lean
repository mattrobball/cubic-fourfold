module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Exterior powers of the complexified cotangent space as alternating forms

For a finite-dimensional real normed space `V`, put `D(V) = V →L[ℝ] ℂ`, a complex vector space under
pointwise addition and complex scalar multiplication, and let `A_k(V) = V [⋀^Fin k]→L[ℝ] ℂ` be the
complex vector space of continuous alternating real-multilinear maps `V^k → ℂ`. The `k`-th exterior
power of `D(V)` over `ℂ` is identified with `A_k(V)` by the determinant pairing.
-/

@[expose] public section

universe u

/-- The identification of the `k`-th exterior power of the complexified cotangent space with the
space of continuous alternating forms with complex values.

The definition returns the family `Φ k V : ⋀[ℂ]^k (V →L[ℝ] ℂ) ≃ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ)` of
complex-linear isomorphisms, indexed by every natural number `k` and every finite-dimensional real
normed space `V` of the universe `u`, together with three facts.

* Determinant formula: `Φ k V (α₁ ∧ ... ∧ αₖ) (v₁, ..., vₖ) = det (αᵢ (vⱼ))`. This includes `k = 0`,
  where the empty determinant is `1`, and every `k` greater than `dim V`, where both sides of the
  isomorphism are zero.
* Degree one: `Φ 1 V` sends `α` to the alternating one-form `v ↦ α v`, so it identifies `A_1(V)` with
  `D(V)` by evaluation on a single vector.
* Naturality: for a continuous real-linear isomorphism `f : V ≃L[ℝ] W`, precomposition of
  `Φ k W u` with `f` in every argument equals `Φ k V` of the image of `u` under the map induced on
  exterior powers by `f^* : D(W) → D(V)`, `α ↦ α ∘ f`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.exterior_covectors"]
noncomputable def HodgeAtoms.exteriorCovectors :
    { Φ : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
        ⋀[ℂ]^k (V →L[ℝ] ℂ) ≃ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) //
      (∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (α : Fin k → (V →L[ℝ] ℂ)) (v : Fin k → V),
          Φ k V (exteriorPower.ιMulti ℂ k α) v = Matrix.det (Matrix.of fun i j => α i (v j))) ∧
      (∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (α : V →L[ℝ] ℂ),
          Φ 1 V (exteriorPower.ιMulti ℂ 1 fun _ => α) =
            ContinuousAlternatingMap.ofSubsingleton ℝ V ℂ (0 : Fin 1) α) ∧
      (∀ (k : ℕ) (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
          (f : V ≃L[ℝ] W) (u : ⋀[ℂ]^k (W →L[ℝ] ℂ)) (v : Fin k → V),
          Φ k W u (fun i => f (v i)) =
            Φ k V (exteriorPower.map k
              { toFun := fun α : W →L[ℝ] ℂ => α.comp (f : V →L[ℝ] W)
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl } u) v) } := by
  classical
  -- the wedge `(α_i) ↦ (v ↦ det (α_i (v_j)))`, built by alternatization
  let psi : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (Fin k → (V →L[ℝ] ℂ)) → (V [⋀^Fin k]→L[ℝ] ℂ) := fun k V _ _ α =>
    ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ).compContinuousLinearMap α)
  have hpsi : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (α : Fin k → (V →L[ℝ] ℂ)) (v : Fin k → V),
      psi k V α v = Matrix.det (Matrix.of fun i j => α i (v j)) := by
    intro k V _ _ α v
    simp only [psi, ContinuousMultilinearMap.alternatization_apply_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp
  have hrow : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [DecidableEq (Fin k)] (L : Fin k → (V →L[ℝ] ℂ)) (i : Fin k) (x : V →L[ℝ] ℂ)
      (v : Fin k → V),
      (Matrix.of fun a j => (Function.update L i x) a (v j)) =
        (Matrix.of fun a j => L a (v j)).updateRow i (fun j => x (v j)) := by
    intro k V _ _ _ L i x v
    ext a j
    obtain rfl | h := eq_or_ne a i <;> simp [*]
  let Psi : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      (V →L[ℝ] ℂ) [⋀^Fin k]→ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) := fun k V _ _ =>
    { toFun := psi k V
      map_update_add' := by
        intro inst L i a b
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin k)
        ext v
        rw [ContinuousAlternatingMap.add_apply, hpsi, hpsi, hpsi, hrow, hrow, hrow]
        have h : (fun j => (a + b) (v j)) = (fun j => a (v j)) + (fun j => b (v j)) := rfl
        rw [h]
        exact Matrix.det_updateRow_add (Matrix.of fun a j => (L a) (v j)) i (fun j => a (v j))
          (fun j => b (v j))
      map_update_smul' := by
        intro inst L i c a
        obtain rfl := Subsingleton.elim inst (instDecidableEqFin k)
        ext v
        rw [ContinuousAlternatingMap.smul_apply, hpsi, hpsi, hrow, hrow]
        have h : (fun j => (c • a) (v j)) = c • (fun j => a (v j)) := rfl
        rw [h, smul_eq_mul]
        exact Matrix.det_updateRow_smul (Matrix.of fun a j => (L a) (v j)) i c (fun j => a (v j))
      map_eq_zero_of_eq' := by
        intro L i j h hij
        ext v
        rw [hpsi]
        exact Matrix.det_zero_of_row_eq hij (by ext; simp [h]) }
  -- the linear map on exterior powers induced by the alternating map `Psi`
  let Phi0 : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      ⋀[ℂ]^k (V →L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) := fun k V _ _ =>
    exteriorPower.alternatingMapLinearEquiv (Psi k V)
  have hPhi0 : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (α : Fin k → (V →L[ℝ] ℂ)) (v : Fin k → V),
      Phi0 k V (exteriorPower.ιMulti ℂ k α) v = Matrix.det (Matrix.of fun i j => α i (v j)) := by
    intro k V _ _ α v
    simp only [Phi0]
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact hpsi k V α v
  -- it is bijective
  have hbij : ∀ (k : ℕ) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V], Function.Bijective (Phi0 k V) := by
    intro k V _ _ _
    have key : ∀ (Phi0 : ⋀[ℂ]^k (V →L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ))
        (hPhi0 : ∀ (α : Fin k → (V →L[ℝ] ℂ)) (v : Fin k → V),
          Phi0 (exteriorPower.ιMulti ℂ k α) v = Matrix.det (Matrix.of fun i j => α i (v j))),
        Function.Bijective Phi0 := by
      intro Phi0 hPhi0
      let ι := Fin (Module.finrank ℝ V)
      let b : Module.Basis ι ℝ V := Module.finBasis ℝ V
      -- the complex basis of `V →L[ℝ] ℂ` dual to `b`
      let e : (V →L[ℝ] ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
        LinearEquiv.ofBijective
          { toFun := fun α i => α (b i)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          ⟨fun α β h => ContinuousLinearMap.coe_injective (b.ext fun i => congrFun h i),
            fun c => ⟨LinearMap.toContinuousLinearMap (b.constr ℝ c),
              funext fun i => Module.Basis.constr_basis b ℝ c i⟩⟩
      let dB : Module.Basis ι ℂ (V →L[ℝ] ℂ) := Module.Basis.ofEquivFun e
      have hdB0 : ∀ i j, dB i (b j) = if i = j then 1 else 0 := by
        intro i j
        have h1 : e (dB i) = Pi.single i 1 := by
          have : dB i = e.symm (Pi.single i 1) := by simp [dB]
          rw [this, e.apply_symm_apply]
        have h2 : dB i (b j) = (Pi.single i 1 : ι → ℂ) j := congrFun h1 j
        rw [h2, Pi.single_apply]
        simp [eq_comm]
      have hdB : ∀ (i : ι) (v : V), dB i v = ((b.coord i v : ℝ) : ℂ) := by
        intro i v
        have h : (dB i : V →ₗ[ℝ] ℂ) =
            (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ b.coord i := by
          refine b.ext fun j => ?_
          simp only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_apply]
          rcases eq_or_ne i j with rfl | h
          · exact (hdB0 i i).trans (by simp)
          · exact (hdB0 i j).trans (by simp [h, h.symm])
        exact LinearMap.congr_fun h v
      -- the exterior products of the dual basis are dual to those of the basis
      have hdiag : ∀ S T : Set.powersetCard ι k,
          Phi0 (exteriorPower.ιMulti_family ℂ k dB S)
              (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm T c)) = if S = T then 1 else 0 := by
        intro S T
        rw [exteriorPower.ιMulti_family, hPhi0]
        have hM : (Matrix.of fun i j => ((dB ∘ (Set.powersetCard.ofFinEmbEquiv.symm S)) i)
            (b (Set.powersetCard.ofFinEmbEquiv.symm T j))) =
            Complex.ofRealHom.mapMatrix (Matrix.of fun i j =>
              b.coord (Set.powersetCard.ofFinEmbEquiv.symm S i)
                (b (Set.powersetCard.ofFinEmbEquiv.symm T j))) := by
          ext i j
          simp [hdB]
        rw [hM, ← RingHom.map_det]
        have hreal : (Matrix.of fun i j => b.coord (Set.powersetCard.ofFinEmbEquiv.symm S i)
            (b (Set.powersetCard.ofFinEmbEquiv.symm T j))).det = if S = T then 1 else 0 := by
          rw [← Matrix.det_transpose]
          have h := exteriorPower.ιMultiDual_apply_ιMulti ℝ k b S
            (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm T c))
          have hT : (Matrix.of fun i j => b.coord (Set.powersetCard.ofFinEmbEquiv.symm S i)
              (b (Set.powersetCard.ofFinEmbEquiv.symm T j))).transpose =
              Matrix.of fun i j => b.coord (Set.powersetCard.ofFinEmbEquiv.symm S j)
                (b (Set.powersetCard.ofFinEmbEquiv.symm T i)) := by
            ext i j; rfl
          rw [hT, ← h]
          by_cases hST : S = T
          · subst hST
            rw [show (if S = S then (1 : ℝ) else 0) = 1 by simp]
            exact exteriorPower.ιMultiDual_apply_diag ℝ k b S
          · rw [show (if S = T then (1 : ℝ) else 0) = 0 by simp [hST]]
            exact exteriorPower.ιMultiDual_apply_nondiag ℝ k b S T hST
        rw [hreal]
        split_ifs <;> simp
      let B : Module.Basis (Set.powersetCard ι k) ℂ (⋀[ℂ]^k (V →L[ℝ] ℂ)) := dB.exteriorPower k
      have hB : ∀ S, B S = exteriorPower.ιMulti_family ℂ k dB S := fun S =>
        exteriorPower.basis_apply ℂ k dB S
      -- expansion of `Phi0 u` in the exterior basis
      have hexp : ∀ (u : ⋀[ℂ]^k (V →L[ℝ] ℂ)) (v : Fin k → V),
          Phi0 u v = ∑ S, B.repr u S * Phi0 (B S) v := by
        intro u v
        conv_lhs => rw [← B.sum_repr u]
        rw [map_sum, ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro u hu
        refine B.ext_elem fun T => ?_
        have h := hexp u (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm T c))
        rw [hu] at h
        simp only [hB, hdiag] at h
        rw [Finset.sum_eq_single T] at h
        · simpa using h.symm
        · intro S _ hS
          simp [hS]
        · intro hT
          exact absurd (Finset.mem_univ T) hT
      · intro ω
        refine ⟨∑ S, ω (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm S c)) • B S, ?_⟩
        ext v
        have hL : Phi0 (∑ S, ω (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm S c)) • B S) v =
            ∑ S, ω (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm S c)) *
              Matrix.det (Matrix.of fun i j =>
                dB (Set.powersetCard.ofFinEmbEquiv.symm S i) (v j)) := by
          rw [map_sum, ContinuousAlternatingMap.sum_apply]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hB,
            exteriorPower.ιMulti_family, hPhi0]
          rfl
        have hR : ω v = ∑ S, ((Matrix.det (Matrix.of fun i j =>
              b.coord (Set.powersetCard.ofFinEmbEquiv.symm S j) (v i)) : ℝ) : ℂ) *
            ω (fun c => b (Set.powersetCard.ofFinEmbEquiv.symm S c)) := by
          have h1 : ω v = (exteriorPower.alternatingMapLinearEquiv ω.toAlternatingMap)
              (exteriorPower.ιMulti ℝ k v) := by
            rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
            rfl
          rw [h1]
          conv_lhs => rw [← (b.exteriorPower k).sum_repr (exteriorPower.ιMulti ℝ k v)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
            exteriorPower.basis_apply, exteriorPower.ιMulti_family,
            exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Complex.real_smul]
          rfl
        rw [hL, hR]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hM : (Matrix.of fun i j => dB (Set.powersetCard.ofFinEmbEquiv.symm S i) (v j)) =
            Complex.ofRealHom.mapMatrix (Matrix.transpose (Matrix.of fun i j =>
              b.coord (Set.powersetCard.ofFinEmbEquiv.symm S j) (v i))) := by
          ext i j
          simp [hdB]
        rw [hM, ← RingHom.map_det, Matrix.det_transpose, mul_comm]
        rfl
    exact key (Phi0 k V) (hPhi0 k V)
  refine ⟨fun k V _ _ _ => LinearEquiv.ofBijective (Phi0 k V) (hbij k V), ?_, ?_, ?_⟩
  · intro k V _ _ _ α v
    exact hPhi0 k V α v
  · intro V _ _ _ α
    ext v
    simp [hPhi0, Matrix.det_unique]
  · intro k V W _ _ _ _ _ _ f u v
    beta_reduce
    rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply]
    have hu : u ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      rw [exteriorPower.map_apply_ιMulti, hPhi0, hPhi0]
      rfl
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, map_add, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.add_apply, hx, hy]
    | smul a x _ hx =>
      rw [map_smul, map_smul, map_smul, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply, hx]
