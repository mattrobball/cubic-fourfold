module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_values
public import TauCeti.Algebra.Module.GradedModule.Internal

public section

open scoped BigOperators DirectSum

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The homogeneous component of an element for an internal grading by the integers: there is an
additive projection which is the identity on the piece and zero on the other pieces. -/
theorem InternalGrading.exists_projection {X : Type} [AddCommGroup X] [Module ℂ X]
    (GX : TauCeti.InternalGrading ℂ X ℤ) (n : ℤ) :
    ∃ π : X →+ X, (∀ x, π x ∈ GX.piece n) ∧ (∀ x ∈ GX.piece n, π x = x) ∧
      ∀ k, k ≠ n → ∀ x ∈ GX.piece k, π x = 0 := by
  classical
  let e : (⨁ i, GX.piece i) ≃+ X :=
    AddEquiv.ofBijective (DirectSum.coeAddMonoidHom GX.piece) GX.isInternal
  have he (k : ℤ) (x : X) (hx : x ∈ GX.piece k) :
      e.symm x = DirectSum.of (fun i => GX.piece i) k ⟨x, hx⟩ := by
    rw [AddEquiv.symm_apply_eq]
    exact (DirectSum.coeAddMonoidHom_of GX.piece k ⟨x, hx⟩).symm
  refine ⟨AddMonoidHom.mk' (fun x => ((e.symm x) n : X)) fun x y => ?_, fun x => (e.symm x n).2,
    fun x hx => ?_, fun k hk x hx => ?_⟩
  · rw [map_add, DirectSum.add_apply, Submodule.coe_add]
  · show ((e.symm x) n : X) = x
    rw [he n x hx, DirectSum.of_eq_same]
  · show ((e.symm x) n : X) = 0
    rw [he k x hx, DirectSum.of_eq_of_ne _ _ _ hk.symm, Submodule.coe_zero]

/-- The component of the image under a homogeneous additive map is the image of a homogeneous
element. -/
theorem InternalGrading.exists_component_preimage {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (GX : TauCeti.InternalGrading ℂ X ℤ)
    (GY : TauCeti.InternalGrading ℂ Y ℤ) (φ : X →+ Y) (e : ℤ)
    (hφ : ∀ i, ∀ x ∈ GX.piece i, φ x ∈ GY.piece (i + e)) (n : ℤ) (π : Y →+ Y)
    (hπ : ∀ y ∈ GY.piece n, π y = y) (hπ0 : ∀ k, k ≠ n → ∀ y ∈ GY.piece k, π y = 0) (x : X) :
    ∃ x' ∈ GX.piece (n - e), φ x' = π (φ x) := by
  classical
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := InternalGrading.exists_projection GX (n - e)
  refine ⟨ρ x, hρ x, ?_⟩
  obtain ⟨u, rfl⟩ := GX.isInternal.2 x
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i y =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hi : i = n - e
    · subst hi
      rw [hρ1 _ y.2, hπ]
      have h := hφ _ _ y.2
      rwa [sub_add_cancel] at h
    · rw [hρ0 i hi _ y.2, map_zero, hπ0 (i + e) (fun h => hi (eq_sub_of_add_eq h)) _ (hφ _ _ y.2)]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, map_add, hu, hv]

variable {H : Type} [AddCommGroup H] [Module ℂ H] {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M] (d : {a : ℕ // 0 < a} → ℕ)

/-- Homogeneous leading values. Suppose that the leading values of two conjugated shifts and of the
quotient of the second by the exponent `a` generate the kernel of a homogeneous map `κ` on the
polynomial values, and that a homogeneous map from the coefficient group is surjective modulo this
kernel. Then every homogeneous polynomial value is the sum of homogeneous leading values. -/
theorem homogeneous_leading_values (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)
    (dM : M →+ ℤ) (dB : BulkIndex[d] → ℤ) (hdB : dB (0, ∅) = 0)
    {L C Γ : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup C] [AddCommGroup Γ] [Module ℂ Γ]
    (GH : TauCeti.InternalGrading ℂ H ℤ) (GrL : TauCeti.InternalGrading ℂ L ℤ)
    (GΓ : TauCeti.InternalGrading ℂ Γ ℤ) (ι : L →+ H)
    (hιdeg : ∀ n, ∀ x ∈ GrL.piece n, ι x ∈ GH.piece n) (σ : C →+ L) (exc : Γ →+ L)
    (CP : ℤ → AddSubgroup C) (ε : ℤ)
    (hσ : ∀ n, ∀ c ∈ CP n, σ c ∈ GrL.piece n) (hexc : ∀ n, ∀ c ∈ GΓ.piece n, exc c ∈ GrL.piece (n + ε))
    (P P₁ P₂ : H →+ H) (p₁ p₂ : M) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hP : ∀ (w : ℤ) (u : M → BulkIndex[d] → L), (∀ q m, u q m ∈ GrL.piece (w - dM q - dB m)) →
      ∃ v : M → BulkIndex[d] → L, (∀ q m, v q m ∈ GrL.piece (w + 2 - dM q - dB m)) ∧
        ∀ q m, bulkKernelConvolution d K (fun q m => ι (v q m)) q m =
          P (bulkKernelConvolution d K (fun q m => ι (u q m)) q m) +
            P₁ (curveTranslate p₁ (bulkKernelConvolution d K fun q m => ι (u q m)) q m) +
            P₂ (curveTranslate p₂ (bulkKernelConvolution d K fun q m => ι (u q m)) q m))
    (A A₁ A₂ : H →+ H) (a b : M) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b + a ≠ 0)
    (hA : ∀ (w : ℤ) (u : M → BulkIndex[d] → L), (∀ q m, u q m ∈ GrL.piece (w - dM q - dB m)) →
      ∃ v : M → BulkIndex[d] → L, (∀ q m, v q m ∈ GrL.piece (w + 2 - dM q - dB m)) ∧
        ∀ q m, bulkKernelConvolution d K (fun q m => ι (v q m)) q m =
          A (bulkKernelConvolution d K (fun q m => ι (u q m)) q m) +
            A₁ (curveTranslate a (bulkKernelConvolution d K fun q m => ι (u q m)) q m) +
            A₂ (curveTranslate (b + a) (bulkKernelConvolution d K fun q m => ι (u q m)) q m))
    (hE : ∀ c : Γ, ∀ e μ, (¬ ∃ e', e' + a = e) → A (K e μ (ι (exc c))) = 0)
    {T : Type} [AddCommGroup T] (κ : L →+ T)
    (hκ : ∀ n, ∀ v ∈ GrL.piece n, ∃ c ∈ CP n, κ (σ c) = κ v)
    (hker : ∀ v : L, κ v = 0 → ∃ (c₁ c₂ : L) (γ : Γ), ι v = P (ι c₁) + A (ι c₂) +
      (A (K a (0, ∅) (ι (exc γ))) + A₁ (ι (exc γ))))
    (n : ℤ) (v : L) (hv : v ∈ GrL.piece n) :
    ∃ c ∈ CP n, ∃ c₁ ∈ GrL.piece (n - 2), ∃ c₂ ∈ GrL.piece (n - 2),
      ∃ γ ∈ GΓ.piece (n - 2 + dM a - ε), ι v = ι (σ c) + P (ι c₁) + A (ι c₂) +
        (A (K a (0, ∅) (ι (exc γ))) + A₁ (ι (exc γ))) := by
  classical
  -- a family concentrated at the zero index
  let pt (x : L) : M → BulkIndex[d] → L := fun q m => if q = 0 ∧ m = (0, ∅) then x else 0
  have hpt (x : L) : pt x 0 (0, ∅) = x := if_pos ⟨rfl, rfl⟩
  have hptw (i : ℤ) (x : L) (hx : x ∈ GrL.piece i) (q m) : pt x q m ∈ GrL.piece (i - dM q - dB m) := by
    by_cases h : q = 0 ∧ m = (0, ∅)
    · obtain ⟨rfl, rfl⟩ := h
      rwa [hpt, map_zero, hdB, sub_zero, sub_zero]
    · rw [show pt x q m = 0 from if_neg h]
      exact Submodule.zero_mem _
  have hpt0 (f : M → BulkIndex[d] → H) : VanishesBelow d f 0 (0, ∅) :=
    vanishesBelow_intro d fun q m hq hm hne => absurd (Prod.ext
      (by
        obtain ⟨e, he⟩ := hq
        by_contra hq0
        have h1 := congrArg wt he
        rw [map_add, map_zero] at h1
        exact absurd h1 (ne_of_gt (add_pos_of_nonneg_of_pos (hwt e) (hwtpos q hq0))))
      (le_antisymm hm (Prod.le_def.mpr ⟨zero_le, Finset.empty_subset _⟩))) hne
  have hPdeg (i : ℤ) (x : L) (hx : x ∈ GrL.piece i) : P (ι x) ∈ GH.piece (i + 2) := by
    obtain ⟨u, hu, hu'⟩ := hP i (pt x) (hptw i x hx)
    have h := (conjugatedShift_lead d wt hwt hwtpos hcan K hK P P₁ P₂ p₁ p₂ hp₁ hp₂ _ _ hu' 0 (0, ∅)
      (hpt0 _)).2
    have h1 := hιdeg _ _ (hu 0 (0, ∅))
    rwa [h, hpt, map_zero, hdB, sub_zero, sub_zero] at h1
  have hAdeg (i : ℤ) (x : L) (hx : x ∈ GrL.piece i) : A (ι x) ∈ GH.piece (i + 2) := by
    obtain ⟨u, hu, hu'⟩ := hA i (pt x) (hptw i x hx)
    have h := (conjugatedShift_lead d wt hwt hwtpos hcan K hK A A₁ A₂ a (b + a) ha hab _ _ hu' 0
      (0, ∅) (hpt0 _)).2
    have h1 := hιdeg _ _ (hu 0 (0, ∅))
    rwa [h, hpt, map_zero, hdB, sub_zero, sub_zero] at h1
  have hQdeg (i : ℤ) (γ : Γ) (hγ : γ ∈ GΓ.piece i) :
      A (K a (0, ∅) (ι (exc γ))) + A₁ (ι (exc γ)) ∈ GH.piece (i + (2 - dM a + ε)) := by
    obtain ⟨u, hu, hu'⟩ := hA (i + ε) (pt (exc γ)) (hptw _ _ (hexc i γ hγ))
    obtain ⟨s, hs, hs'⟩ := conjugatedShift_divisible d wt hwt hwtpos hcan K hK A A₁ A₂ a b hb
      (Set.range fun c => ι (exc c)) (by rintro _ ⟨c, rfl⟩; exact hE c) _ _
      (fun q m => by
        by_cases h : q = 0 ∧ m = (0, ∅)
        · exact ⟨γ, congrArg ι (if_pos h).symm⟩
        · refine ⟨0, ?_⟩
          show ι (exc 0) = ι (pt (exc γ) q m)
          rw [show pt (exc γ) q m = 0 from if_neg h, map_zero]) hu'
    have h2 := (hs' 0 (0, ∅) (hpt0 _)).2
    have h3 := congrFun (congrFun hs (0 + a)) (0, ∅)
    rw [curveTranslate_add hcan, h2, hpt] at h3
    have h1 := hιdeg _ _ (hu (0 + a) (0, ∅))
    rw [h3, zero_add, hdB, sub_zero] at h1
    have h4 : i + ε + 2 - dM a = i + (2 - dM a + ε) := by ring
    rwa [h4] at h1
  obtain ⟨c, hc, hcκ⟩ := hκ n v hv
  obtain ⟨c₁, c₂, γ, h⟩ := hker (v - σ c) (by rw [map_sub, hcκ, sub_self])
  obtain ⟨π, -, hπ1, hπ0⟩ := InternalGrading.exists_projection GH n
  obtain ⟨c₁', hc₁, h₁⟩ := InternalGrading.exists_component_preimage GrL GH (P.comp ι) 2 hPdeg n π
    hπ1 hπ0 c₁
  obtain ⟨c₂', hc₂, h₂⟩ := InternalGrading.exists_component_preimage GrL GH (A.comp ι) 2 hAdeg n π
    hπ1 hπ0 c₂
  obtain ⟨γ', hγ, h₃⟩ := InternalGrading.exists_component_preimage GΓ GH
    (((A.comp (K a (0, ∅)).toAddMonoidHom).comp (ι.comp exc)) + A₁.comp (ι.comp exc))
    (2 - dM a + ε) hQdeg n π hπ1 hπ0 γ
  refine ⟨c, hc, c₁', hc₁, c₂', hc₂, γ', ?_, ?_⟩
  · have h4 : n - 2 + dM a - ε = n - (2 - dM a + ε) := by ring
    rwa [h4]
  · have h5 := hπ1 _ (hιdeg n _ (Submodule.sub_mem _ hv (hσ n c hc)))
    rw [h, map_add, map_add] at h5
    have h6 : ι v = ι (σ c) + ι (v - σ c) := by rw [map_sub, add_sub_cancel]
    rw [h6, h, ← h5]
    have h₁' : P (ι c₁') = π (P (ι c₁)) := h₁
    have h₂' : A (ι c₂') = π (A (ι c₂)) := h₂
    have h₃' : A (K a (0, ∅) (ι (exc γ'))) + A₁ (ι (exc γ')) =
        π (A (K a (0, ∅) (ι (exc γ))) + A₁ (ι (exc γ))) := h₃
    rw [h₁', h₂', h₃', add_assoc (ι (σ c)), add_assoc (ι (σ c))]

end HodgeAtoms
