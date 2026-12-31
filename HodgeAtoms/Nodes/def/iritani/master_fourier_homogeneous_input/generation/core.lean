module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.shift_values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.triangular

public section

open scoped BigOperators

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable {H : Type} [AddCommGroup H] [Module ℂ H] {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M] (d : {a : ℕ // 0 < a} → ℕ)

/-- For a unipotent kernel and a shift which is a sum of maps of translated values, there is an
additive operator on families whose convolution with the kernel is the shift of the convolution. -/
private theorem exists_conjugatedShift (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)
    (A A₁ A₂ : H →+ H) (a₁ a₂ : M) :
    ∃ P : (M → BulkIndex[d] → H) →+ (M → BulkIndex[d] → H), ∀ f q m,
      bulkKernelConvolution d K (P f) q m =
        A (bulkKernelConvolution d K f q m) +
          A₁ (curveTranslate a₁ (bulkKernelConvolution d K f) q m) +
          A₂ (curveTranslate a₂ (bulkKernelConvolution d K f) q m) := by
  let e : (M → BulkIndex[d] → H) ≃+ (M → BulkIndex[d] → H) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (bulkKernelConvolution d K) (bulkKernelConvolution_add d K))
      ⟨bulkKernelConvolution_injective d wt hwt hwtpos hcan K hK,
        bulkKernelConvolution_surjective d wt hwt hwtpos hcan K hK⟩
  let shift : (M → BulkIndex[d] → H) →+ (M → BulkIndex[d] → H) :=
    AddMonoidHom.mk' (fun f q m => A (f q m) + A₁ (curveTranslate a₁ f q m) +
      A₂ (curveTranslate a₂ f q m)) fun f f' => funext₂ fun q m => by
        simp only [curveTranslate_add_family, Pi.add_apply, map_add]
        abel
  exact ⟨e.symm.toAddMonoidHom.comp (shift.comp e.toAddMonoidHom), fun f q m =>
    congrFun (congrFun (e.apply_symm_apply (shift (e f))) q) m⟩

/-- Generation by two conjugated shifts, in abstract form. Let `L` be a graded group of polynomial
values inside the group `H` of rational values, and let the two conjugated shifts preserve the
families with values in `L`, raising the weight by two. Suppose that every homogeneous value is the
sum of a value coming from the coefficient group `C`, the leading value of the first shift, the
leading value of the second shift, and the leading value of the quotient by the exponent `a` of the
second shift on a value coming from `Γ`. Then every homogeneous family with values in `L` is the sum
of a family coming from `C`, the first shift of a homogeneous family, and the quotient by the
exponent `a` of the second shift of a homogeneous family. -/
theorem generation_of_leading_values (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (hK : K 0 (0, ∅) = LinearMap.id)
    (dM : M →+ ℤ) (dB : BulkIndex[d] → ℤ)
    {L C Γ : Type} [AddCommGroup L] [AddCommGroup C] [AddCommGroup Γ]
    (ι : L →+ H) (σ : C →+ L) (exc : Γ →+ L)
    (LP : ℤ → AddSubgroup L) (CP : ℤ → AddSubgroup C) (ΓP : ℤ → AddSubgroup Γ) (ε : ℤ)
    (hσ : ∀ n, ∀ c ∈ CP n, σ c ∈ LP n) (hexc : ∀ n, ∀ c ∈ ΓP n, exc c ∈ LP (n + ε))
    -- the first shift
    (P P₁ P₂ : H →+ H) (p₁ p₂ : M) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hP : ∀ (w : ℤ) (u : M → BulkIndex[d] → L), (∀ q m, u q m ∈ LP (w - dM q - dB m)) →
      ∃ v : M → BulkIndex[d] → L, (∀ q m, v q m ∈ LP (w + 2 - dM q - dB m)) ∧
        ∀ q m, bulkKernelConvolution d K (fun q m => ι (v q m)) q m =
          P (bulkKernelConvolution d K (fun q m => ι (u q m)) q m) +
            P₁ (curveTranslate p₁ (bulkKernelConvolution d K fun q m => ι (u q m)) q m) +
            P₂ (curveTranslate p₂ (bulkKernelConvolution d K fun q m => ι (u q m)) q m))
    -- the second shift
    (A A₁ A₂ : H →+ H) (a b : M) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b + a ≠ 0)
    (hA : ∀ (w : ℤ) (u : M → BulkIndex[d] → L), (∀ q m, u q m ∈ LP (w - dM q - dB m)) →
      ∃ v : M → BulkIndex[d] → L, (∀ q m, v q m ∈ LP (w + 2 - dM q - dB m)) ∧
        ∀ q m, bulkKernelConvolution d K (fun q m => ι (v q m)) q m =
          A (bulkKernelConvolution d K (fun q m => ι (u q m)) q m) +
            A₁ (curveTranslate a (bulkKernelConvolution d K fun q m => ι (u q m)) q m) +
            A₂ (curveTranslate (b + a) (bulkKernelConvolution d K fun q m => ι (u q m)) q m))
    (hE : ∀ c : Γ, ∀ e μ, (¬ ∃ e', e' + a = e) → A (K e μ (ι (exc c))) = 0)
    -- the leading values
    (hlead : ∀ n, ∀ v ∈ LP n, ∃ c ∈ CP n, ∃ c₁ ∈ LP (n - 2), ∃ c₂ ∈ LP (n - 2),
      ∃ γ ∈ ΓP (n - 2 + dM a - ε), ι v = ι (σ c) + P (ι c₁) + A (ι c₂) +
        (A (K a (0, ∅) (ι (exc γ))) + A₁ (ι (exc γ))))
    (w : ℤ) (v : M → BulkIndex[d] → L) (hv : ∀ q m, v q m ∈ LP (w - dM q - dB m)) :
    ∃ (c : M → BulkIndex[d] → C) (u₁ u₂ : M → BulkIndex[d] → L) (g₁ s : M → BulkIndex[d] → H),
      (∀ q m, c q m ∈ CP (w - dM q - dB m)) ∧ (∀ q m, u₁ q m ∈ LP (w - 2 - dM q - dB m)) ∧
      (∀ q m, u₂ q m ∈ LP (w - 2 + dM a - dM q - dB m)) ∧
      (∀ q m, bulkKernelConvolution d K g₁ q m =
          P (bulkKernelConvolution d K (fun q m => ι (u₁ q m)) q m) +
            P₁ (curveTranslate p₁ (bulkKernelConvolution d K fun q m => ι (u₁ q m)) q m) +
            P₂ (curveTranslate p₂ (bulkKernelConvolution d K fun q m => ι (u₁ q m)) q m)) ∧
      (∀ q m, bulkKernelConvolution d K (curveTranslate a s) q m =
          A (bulkKernelConvolution d K (fun q m => ι (u₂ q m)) q m) +
            A₁ (curveTranslate a (bulkKernelConvolution d K fun q m => ι (u₂ q m)) q m) +
            A₂ (curveTranslate (b + a) (bulkKernelConvolution d K fun q m => ι (u₂ q m)) q m)) ∧
      ∀ q m, ι (v q m) = ι (σ (c q m)) + g₁ q m + s q m := by
  classical
  obtain ⟨S, hS⟩ := exists_conjugatedShift d wt hwt hwtpos hcan K hK P P₁ P₂ p₁ p₂
  obtain ⟨R, hR⟩ := exists_conjugatedShift d wt hwt hwtpos hcan K hK A A₁ A₂ a (b + a)
  have hinj := bulkKernelConvolution_injective d wt hwt hwtpos hcan K hK
  -- the shifts have values in `L`, with the expected weight
  have hSL (w : ℤ) (u : M → BulkIndex[d] → L) (hu : ∀ q m, u q m ∈ LP (w - dM q - dB m)) (q m) :
      ∃ x ∈ LP (w + 2 - dM q - dB m), ι x = S (fun q m => ι (u q m)) q m := by
    obtain ⟨x, hx, hx'⟩ := hP w u hu
    have he : (fun q m => ι (x q m)) = S (fun q m => ι (u q m)) :=
      hinj (funext₂ fun q m => (hx' q m).trans (hS _ q m).symm)
    exact ⟨x q m, hx q m, congrFun (congrFun he q) m⟩
  have hRL (w : ℤ) (u : M → BulkIndex[d] → L) (hu : ∀ q m, u q m ∈ LP (w - dM q - dB m)) (q m) :
      ∃ x ∈ LP (w + 2 - dM q - dB m), ι x = R (fun q m => ι (u q m)) q m := by
    obtain ⟨x, hx, hx'⟩ := hA w u hu
    have he : (fun q m => ι (x q m)) = R (fun q m => ι (u q m)) :=
      hinj (funext₂ fun q m => (hx' q m).trans (hR _ q m).symm)
    exact ⟨x q m, hx q m, congrFun (congrFun he q) m⟩
  -- the leading values
  have hS0 (f : M → BulkIndex[d] → H) (q m) (hf : VanishesBelow d f q m) : S f q m = P (f q m) :=
    (conjugatedShift_lead d wt hwt hwtpos hcan K hK P P₁ P₂ p₁ p₂ hp₁ hp₂ f (S f) (hS f) q m hf).2
  have hR0 (f : M → BulkIndex[d] → H) (q m) (hf : VanishesBelow d f q m) : R f q m = A (f q m) :=
    (conjugatedShift_lead d wt hwt hwtpos hcan K hK A A₁ A₂ a (b + a) ha hab f (R f) (hR f) q m
      hf).2
  have hdiv (f : M → BulkIndex[d] → Γ) := conjugatedShift_divisible d wt hwt hwtpos hcan K hK
    A A₁ A₂ a b hb (Set.range fun c => ι (exc c)) (by rintro _ ⟨c, rfl⟩; exact hE c)
    (fun q m => ι (exc (f q m))) (R fun q m => ι (exc (f q m))) (fun q m => ⟨f q m, rfl⟩) (hR _)
  have hQ0 (f : M → BulkIndex[d] → Γ) (q m)
      (hf : VanishesBelow d (fun q m => ι (exc (f q m))) q m) :
      R (fun q m => ι (exc (f q m))) (q + a) m =
        A (K a (0, ∅) (ι (exc (f q m)))) + A₁ (ι (exc (f q m))) := by
    obtain ⟨s, hs, hs'⟩ := hdiv f
    rw [hs, curveTranslate_add hcan]
    exact (hs' q m hf).2
  -- the triangular system
  let n (j : M × BulkIndex[d]) : ℤ := w - dM j.1 - dB j.2
  let U (j : M × BulkIndex[d]) : Type :=
    CP (n j) × LP (n j - 2) × LP (n j - 2) × ΓP (n j - 2 + dM a - ε)
  let f₁ (u : ∀ j, U j) (q m) : H := ι (u (q, m)).2.1
  let f₂ (u : ∀ j, U j) (q m) : H := ι (u (q, m)).2.2.1
  let f₃ (u : ∀ j, U j) (q m) : H := ι (exc (u (q, m)).2.2.2)
  let F : (∀ j, U j) →+ (M × BulkIndex[d] → H) :=
    AddMonoidHom.mk' (fun u j => ι (σ (u j).1) + S (f₁ u) j.1 j.2 + R (f₂ u) j.1 j.2 +
      R (f₃ u) (j.1 + a) j.2) fun u u' => funext fun j => by
        have h1 : f₁ (u + u') = f₁ u + f₁ u' := funext₂ fun q m => map_add ι _ _
        have h2 : f₂ (u + u') = f₂ u + f₂ u' := funext₂ fun q m => map_add ι _ _
        have h3 : f₃ (u + u') = f₃ u + f₃ u' := funext₂ fun q m =>
          (congrArg ι (map_add exc _ _)).trans (map_add ι _ _)
        have h0 : ι (σ ((u + u') j).1) = ι (σ (u j).1) + ι (σ (u' j).1) :=
          (congrArg ι (map_add σ _ _)).trans (map_add ι _ _)
        rw [h1, h2, h3, h0, map_add, map_add, map_add]
        simp only [Pi.add_apply]
        abel
  have hF (u : ∀ j, U j) (j) : F u j = ι (σ (u j).1) + S (f₁ u) j.1 j.2 + R (f₂ u) j.1 j.2 +
      R (f₃ u) (j.1 + a) j.2 := rfl
  have hw₁ (u : ∀ j, U j) (q m) : ((u (q, m)).2.1 : L) ∈ LP (w - 2 - dM q - dB m) := by
    have h : w - 2 - dM q - dB m = n (q, m) - 2 := by simp only [n]; ring
    rw [h]
    exact (u (q, m)).2.1.2
  have hw₂ (u : ∀ j, U j) (q m) : ((u (q, m)).2.2.1 : L) ∈ LP (w - 2 - dM q - dB m) := by
    have h : w - 2 - dM q - dB m = n (q, m) - 2 := by simp only [n]; ring
    rw [h]
    exact (u (q, m)).2.2.1.2
  have hw₃ (u : ∀ j, U j) (q m) :
      exc (u (q, m)).2.2.2 ∈ LP (w - 2 + dM a - dM q - dB m) := by
    have h : w - 2 + dM a - dM q - dB m = n (q, m) - 2 + dM a - ε + ε := by simp only [n]; ring
    rw [h]
    exact hexc _ _ (u (q, m)).2.2.2.2
  -- the value of the system at a family vanishing below an index
  have hFlead (u : ∀ j, U j) (j : M × BulkIndex[d])
      (h : ∀ i : M × BulkIndex[d], ((∃ e, e + i.1 = j.1) ∧ i.2 ≤ j.2 ∧ i ≠ j) → u i = 0) :
      F u j = ι (σ (u j).1) + P (ι (u j).2.1) + A (ι (u j).2.2.1) +
        (A (K a (0, ∅) (ι (exc (u j).2.2.2))) + A₁ (ι (exc (u j).2.2.2))) := by
    have h1 : VanishesBelow d (f₁ u) j.1 j.2 := vanishesBelow_intro d fun q m hq hm hne => by
      show ι ((u (q, m)).2.1 : L) = 0
      rw [h (q, m) ⟨hq, hm, hne⟩]
      exact map_zero ι
    have h2 : VanishesBelow d (f₂ u) j.1 j.2 := vanishesBelow_intro d fun q m hq hm hne => by
      show ι ((u (q, m)).2.2.1 : L) = 0
      rw [h (q, m) ⟨hq, hm, hne⟩]
      exact map_zero ι
    have h3 : VanishesBelow d (f₃ u) j.1 j.2 := vanishesBelow_intro d fun q m hq hm hne => by
      show ι (exc ((u (q, m)).2.2.2 : Γ)) = 0
      rw [h (q, m) ⟨hq, hm, hne⟩]
      exact (congrArg ι (map_zero exc)).trans (map_zero ι)
    rw [hF, hS0 _ _ _ h1, hR0 _ _ _ h2]
    exact congrArg _ (hQ0 (fun q m => (u (q, m)).2.2.2) j.1 j.2 h3)
  obtain ⟨u, hu⟩ := exists_solution_of_wellFounded_triangular
    (bulkIndexBelow_wellFounded d wt hwt hwtpos hcan) (U := U)
    (fun j => (LP (n j)).map ι) F (fun u j => by
      rw [hF]
      refine add_mem (add_mem (add_mem ⟨_, hσ _ _ (u j).1.2, rfl⟩ ?_) ?_) ?_
      · obtain ⟨x, hx, hx'⟩ := hSL (w - 2) (fun q m => (u (q, m)).2.1) (hw₁ u) j.1 j.2
        refine ⟨x, ?_, hx'⟩
        rwa [sub_add_cancel] at hx
      · obtain ⟨x, hx, hx'⟩ := hRL (w - 2) (fun q m => (u (q, m)).2.2.1) (hw₂ u) j.1 j.2
        refine ⟨x, ?_, hx'⟩
        rwa [sub_add_cancel] at hx
      · obtain ⟨x, hx, hx'⟩ := hRL (w - 2 + dM a) (fun q m => exc (u (q, m)).2.2.2) (hw₃ u)
          (j.1 + a) j.2
        refine ⟨x, ?_, hx'⟩
        have h : w - 2 + dM a + 2 - dM (j.1 + a) - dB j.2 = n j := by
          simp only [n, map_add]
          ring
        rwa [h] at hx)
    (fun u j h h0 => by
      rw [hFlead u j h, h0]
      show ι (σ 0) + P (ι 0) + A (ι 0) + (A (K a (0, ∅) (ι (exc 0))) + A₁ (ι (exc 0))) = 0
      simp only [map_zero, add_zero])
    (fun j x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨c, hc, c₁, hc₁, c₂, hc₂, γ, hγ, h⟩ := hlead _ y hy
      refine ⟨Pi.single j ⟨⟨c, hc⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨γ, hγ⟩⟩,
        fun i hi => Pi.single_eq_of_ne hi.2.2 _, ?_⟩
      rw [hFlead _ j fun i hi => Pi.single_eq_of_ne hi.2.2 _, Pi.single_eq_same]
      exact h.symm)
    (fun j => ι (v j.1 j.2)) (fun j => ⟨_, hv j.1 j.2, rfl⟩)
  -- the second input is the exceptional part plus the translate of the third family
  let e₂ (q m) : L := (u (q, m)).2.2.1
  obtain ⟨s, hs, -⟩ := hdiv fun q m => (u (q, m)).2.2.2
  refine ⟨fun q m => (u (q, m)).1, fun q m => (u (q, m)).2.1,
    fun q m => exc (u (q, m)).2.2.2 + curveTranslate a e₂ q m, S (f₁ u), s + R (f₂ u),
    fun q m => (u (q, m)).1.2, hw₁ u, fun q m => add_mem (hw₃ u q m) ?_, hS _, ?_, fun q m => ?_⟩
  · by_cases h : ∃ q', q' + a = q
    · obtain ⟨q', rfl⟩ := h
      rw [curveTranslate_add hcan, map_add]
      have h : w - 2 + dM a - (dM q' + dM a) - dB m = w - 2 - dM q' - dB m := by ring
      rw [h]
      exact hw₂ u q' m
    · rw [curveTranslate_eq_zero a _ q m h]
      exact zero_mem _
  · have h1 : curveTranslate a (s + R (f₂ u)) = R (f₃ u + curveTranslate a (f₂ u)) := by
      have h2 : curveTranslate a (R (f₂ u)) = R (curveTranslate a (f₂ u)) :=
        hinj (funext₂ fun q m => (conjugatedShift_translate d hcan K A A₁ A₂ a (b + a) a (f₂ u)
          (R (f₂ u)) (hR _) q m).trans (hR _ q m).symm)
      rw [curveTranslate_add_family, map_add, h2]
      exact congrArg (· + _) hs.symm
    have h3 : (fun q m => ι (exc (u (q, m)).2.2.2 + curveTranslate a e₂ q m)) =
        f₃ u + curveTranslate a (f₂ u) := funext₂ fun q m =>
      (map_add ι _ _).trans (congrArg (_ + ·) (curveTranslate_map a ι e₂ q m))
    rw [h1, h3]
    exact hR _
  · have h1 := congrFun hu (q, m)
    have h2 : R (f₃ u) (q + a) m = s q m :=
      (congrFun (congrFun hs (q + a)) m).trans (curveTranslate_add hcan a s q m)
    rw [hF] at h1
    refine h1.symm.trans ?_
    show _ + S (f₁ u) q m + R (f₂ u) q m + R (f₃ u) (q + a) m = _ + S (f₁ u) q m + (s q m + R (f₂ u) q m)
    rw [h2]
    abel

end HodgeAtoms
