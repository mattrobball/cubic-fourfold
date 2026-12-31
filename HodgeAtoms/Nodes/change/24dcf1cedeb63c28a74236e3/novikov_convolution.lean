module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.graded_novikov_completion
public import TauCeti.RingTheory.HahnSeries.Bilinear
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.single_mem_loopDegreePiece

public noncomputable section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion
open Finset Pointwise

section Finsupp

variable {α β γ : Type} {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

/-- The convolution of finitely supported functions along an operation `op` on exponents and a
bilinear map `b` on coefficients. -/
def finsuppConvolution (op : α → β → γ) (b : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    (α →₀ A) →ₗ[ℂ] (β →₀ B) →ₗ[ℂ] (γ →₀ C) :=
  Finsupp.lsum ℂ fun i => LinearMap.flip <| Finsupp.lsum ℂ fun j => LinearMap.flip <|
    b.compr₂ (Finsupp.lsingle (op i j))

/-- The convolution of two monomials. -/
theorem finsuppConvolution_single (op : α → β → γ) (b : A →ₗ[ℂ] B →ₗ[ℂ] C) (i : α) (j : β)
    (x : A) (y : B) :
    finsuppConvolution op b (Finsupp.single i x) (Finsupp.single j y) =
      Finsupp.single (op i j) (b x y) := by
  simp [finsuppConvolution]

end Finsupp

/-- The degree-`w` part of the completed coefficients `H_T^*(Y; ℂ)[[b]]`. -/
abbrev coefficientPiece (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : {a : ℕ // 0 < a} → ℕ) (w : ℤ) : Submodule ℂ (borelBulkCompletion Y d) :=
  piece (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d) w

variable {Y Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
  [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
  [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]
  {d : {a : ℕ // 0 < a} → ℕ}
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  {ι ι₁ ι₂ ι₃ : Type} (degι : ι → ℤ) (deg₁ : ι₁ → ℤ) (deg₂ : ι₂ → ℤ) (deg₃ : ι₃ → ℤ)

/-- The Novikov Cauchy convolution of Laurent coefficients. -/
@[blueprint "laurent_novikov_convolution"]
def laurentNovikovConvolution
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d) :
    LaurentNovikovModule M (borelBulkCompletion Y₁ d) →ₗ[ℂ] LaurentNovikovModule M (borelBulkCompletion Y₂ d) →ₗ[ℂ]
      LaurentNovikovModule M (borelBulkCompletion Y₃ d) :=
  finsuppConvolution (fun m m' => m + m')
    ((HahnModule.convolution ℤ b).compl₁₂
      (HahnModule.ofLinearEquiv ℂ).toLinearMap
      (HahnModule.ofLinearEquiv ℂ).toLinearMap)

/-- A linear map sends an element of the Laurent Novikov module into a submodule when it does
so for each of its monomials `Q^m` summands. -/
theorem laurentModule_induction {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ] V) (S : Submodule ℂ V)
    (f : LaurentNovikovModule M (borelBulkCompletion Y d))
    (h : ∀ m, L (Finsupp.single m (f m)) ∈ S) : L f ∈ S := by
  have hf : (∑ m ∈ f.support, Finsupp.single m (f m)) = f := by
    simpa [Finsupp.sum] using Finsupp.sum_single f
  rw [← hf, map_sum]
  exact Submodule.sum_mem _ fun m _ => h m

/-- The Laurent convolution has the sum total degree, together with the coefficient shift:
`degM` is additive on Novikov exponents, finite support in `M` and the Hahn lower bound make
both convolution sums finite, and a Laurent exponent `n` contributes `2n` to the total
degree. -/
theorem laurentNovikovConvolution_mem
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c))
    (u v : ℤ) (f : LaurentNovikovModule M (borelBulkCompletion Y₁ d)) (g : LaurentNovikovModule M (borelBulkCompletion Y₂ d))
    (hf : f ∈ laurentNovikovDegreePiece Y₁ d degM u)
    (hg : g ∈ laurentNovikovDegreePiece Y₂ d degM v) :
    laurentNovikovConvolution b f g ∈
      laurentNovikovDegreePiece Y₃ d degM (u + v + c) := by
  rw [mem_laurentNovikovDegreePiece_iff] at hf hg
  have hsingle : ∀ (m m' : M) (X : LaurentSeries (borelBulkCompletion Y₁ d))
      (Y : LaurentSeries (borelBulkCompletion Y₂ d)),
      (∀ n, X.coeff n ∈ coefficientPiece Y₁ d (u - degM m + 2 * n)) →
      (∀ n, Y.coeff n ∈ coefficientPiece Y₂ d (v - degM m' + 2 * n)) →
      laurentNovikovConvolution b (Finsupp.single m X) (Finsupp.single m' Y) ∈
        laurentNovikovDegreePiece Y₃ d degM (u + v + c) := by
    intro m m' X Y hX hY
    classical
    rw [laurentNovikovConvolution, finsuppConvolution_single,
      mem_laurentNovikovDegreePiece_iff]
    intro m'' n''
    by_cases hm : m + m' = m''
    · subst hm
      rw [Finsupp.single_eq_same, LinearMap.compl₁₂_apply, HahnModule.coeff_convolution]
      refine Submodule.sum_mem _ fun ij hij => ?_
      have hsum : ij.1 + ij.2 = n'' := (mem_antidiagonal.mp hij).2.2
      have h := hb _ _ _ _ (hX ij.1) (hY ij.2)
      have hdeg : (u - degM m + 2 * ij.1) + (v - degM m' + 2 * ij.2) + c =
          u + v + c - degM (m + m') + 2 * n'' := by
        rw [map_add, ← hsum]; ring
      rw [hdeg] at h
      simpa using h
    · rw [Finsupp.single_apply, if_neg hm, HahnSeries.coeff_zero]
      exact Submodule.zero_mem _
  refine laurentModule_induction ((laurentNovikovConvolution b).flip g) _ f fun m => ?_
  rw [LinearMap.flip_apply]
  refine laurentModule_induction _ _ g fun m' => ?_
  exact hsingle m m' (f m) (g m') (fun n => hf m n) (fun n => hg m' n)

/-- Laurent convolution preserves the energy filtration in the left variable. -/
theorem laurentNovikovConvolution_filtration_left (he : ∀ m, 0 ≤ energy m)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d)
    (n : ℕ) (f : LaurentNovikovModule M (borelBulkCompletion Y₁ d)) (g : LaurentNovikovModule M (borelBulkCompletion Y₂ d))
    (hf : f ∈ laurentNovikovEnergyFiltration Y₁ d energy n) :
    laurentNovikovConvolution b f g ∈
      laurentNovikovEnergyFiltration Y₃ d energy n := by
  refine laurentModule_induction ((laurentNovikovConvolution b).flip g) _ f fun m => ?_
  rw [LinearMap.flip_apply]
  refine laurentModule_induction _ _ g fun m' => ?_
  rw [laurentNovikovConvolution, finsuppConvolution_single]
  by_cases h0 : f m = 0
  · simp [h0]
  · apply Finsupp.single_mem_supported
    have h : (n : ℝ) ≤ energy m := hf (Finsupp.mem_support_iff.2 h0)
    change (n : ℝ) ≤ energy (m + m')
    rw [map_add]
    linarith [he m']

/-- Laurent convolution preserves the energy filtration in the right variable. -/
theorem laurentNovikovConvolution_filtration_right (he : ∀ m, 0 ≤ energy m)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d)
    (n : ℕ) (f : LaurentNovikovModule M (borelBulkCompletion Y₁ d)) (g : LaurentNovikovModule M (borelBulkCompletion Y₂ d))
    (hg : g ∈ laurentNovikovEnergyFiltration Y₂ d energy n) :
    laurentNovikovConvolution b f g ∈
      laurentNovikovEnergyFiltration Y₃ d energy n := by
  refine laurentModule_induction (laurentNovikovConvolution b f) _ g fun m' => ?_
  refine laurentModule_induction ((laurentNovikovConvolution b).flip
      (Finsupp.single m' (g m'))) _ f fun m => ?_
  rw [LinearMap.flip_apply, laurentNovikovConvolution, finsuppConvolution_single]
  by_cases h0 : g m' = 0
  · simp [h0]
  · apply Finsupp.single_mem_supported
    have h : (n : ℝ) ≤ energy m' := hg (Finsupp.mem_support_iff.2 h0)
    change (n : ℝ) ≤ energy (m + m')
    rw [map_add]
    linarith [he m]

/-- The continuous completion of Laurent coefficient convolution in the Novikov energy. -/
@[blueprint "completed_laurent_novikov_convolution"]
def completedLaurentNovikovConvolution (he : ∀ m, 0 ≤ energy m)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ]
      borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c)) :
    gradedLaurentNovikovCompletion Y₁ d degM energy →ₗ[ℂ]
      gradedLaurentNovikovCompletion Y₂ d degM energy →ₗ[ℂ]
        gradedLaurentNovikovCompletion Y₃ d degM energy :=
  bilinearMap
    (laurentNovikovDegreePiece Y₁ d degM)
      (laurentNovikovEnergyFiltration Y₁ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₁ d energy)
    (laurentNovikovDegreePiece Y₂ d degM)
      (laurentNovikovEnergyFiltration Y₂ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₂ d energy)
    (laurentNovikovDegreePiece Y₃ d degM)
      (laurentNovikovEnergyFiltration Y₃ d energy)
      (laurentNovikovEnergyFiltration_antitone Y₃ d energy)
    (laurentNovikovConvolution b) c
    (laurentNovikovConvolution_mem degM b c hb)
    (laurentNovikovConvolution_filtration_left energy he b)
    (laurentNovikovConvolution_filtration_right energy he b)

omit [AddCommMonoid M] in
/-- A linear map sends an element of the Novikov module into a submodule when it does so for each
of its monomials. -/
theorem novikovModule_induction {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : FormalLoop.LoopPolynomials (borelBulkCompletion Y d) M ι →ₗ[ℂ] V) (S : Submodule ℂ V) (f : FormalLoop.LoopPolynomials (borelBulkCompletion Y d) M ι)
    (h : ∀ m i, L (Finsupp.single m (Finsupp.single i (f m i))) ∈ S) : L f ∈ S := by
  have hf : f = ∑ m ∈ f.support, ∑ i ∈ (f m).support,
      Finsupp.single m (Finsupp.single i (f m i)) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => rw [← Finsupp.sum_single (f m)]
    rw [Finsupp.sum, Finsupp.single_finsetSum]
  rw [hf, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => h m i

/-- The convolution of two Novikov modules along an operation on their second exponents and a
bilinear map on coefficients. -/
def novikovConvolution (op : ι₁ → ι₂ → ι₃)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d) :
    FormalLoop.LoopPolynomials (borelBulkCompletion Y₁ d) M ι₁ →ₗ[ℂ] FormalLoop.LoopPolynomials (borelBulkCompletion Y₂ d) M ι₂ →ₗ[ℂ] FormalLoop.LoopPolynomials (borelBulkCompletion Y₃ d) M ι₃ :=
  finsuppConvolution (fun m m' => m + m') (finsuppConvolution op b)

/-- The convolution adds degrees, up to the shift of the bilinear map on coefficients. -/
theorem novikovConvolution_mem (op : ι₁ → ι₂ → ι₃)
    (hop : ∀ i j, deg₃ (op i j) = deg₁ i + deg₂ j)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c))
    (u v : ℤ) (f : FormalLoop.LoopPolynomials (borelBulkCompletion Y₁ d) M ι₁) (g : FormalLoop.LoopPolynomials (borelBulkCompletion Y₂ d) M ι₂)
    (hf : f ∈ FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)) degM deg₁ u)
    (hg : g ∈ FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)) degM deg₂ v) :
    novikovConvolution op b f g ∈ FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)) degM deg₃ (u + v + c) := by
  refine novikovModule_induction ((novikovConvolution op b).flip g) _ f fun m i => ?_
  rw [LinearMap.flip_apply]
  refine novikovModule_induction _ _ g fun m' j => ?_
  rw [novikovConvolution, finsuppConvolution_single, finsuppConvolution_single]
  refine FormalLoop.single_mem_loopDegreePiece _ degM deg₃ _ _ _ _ ?_
  have h := hb _ _ _ _ (hf m i) (hg m' j)
  have hdeg : u - degM m - deg₁ i + (v - degM m' - deg₂ j) + c =
      u + v + c - degM (m + m') - deg₃ (op i j) := by
    rw [hop, map_add]; ring
  rwa [hdeg] at h

/-- The convolution preserves the energy filtration in the left variable. -/
theorem novikovConvolution_filtration_left (he : ∀ m, 0 ≤ energy m) (op : ι₁ → ι₂ → ι₃)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (n : ℕ) (f : FormalLoop.LoopPolynomials (borelBulkCompletion Y₁ d) M ι₁) (g : FormalLoop.LoopPolynomials (borelBulkCompletion Y₂ d) M ι₂)
    (hf : f ∈ novikovEnergyFiltration Y₁ d energy ι₁ n) :
    novikovConvolution op b f g ∈ novikovEnergyFiltration Y₃ d energy ι₃ n := by
  refine novikovModule_induction ((novikovConvolution op b).flip g) _ f fun m i => ?_
  rw [LinearMap.flip_apply]
  refine novikovModule_induction _ _ g fun m' j => ?_
  rw [novikovConvolution, finsuppConvolution_single, finsuppConvolution_single]
  by_cases h0 : f m = 0
  · rw [h0]; simp
  · refine Finsupp.single_mem_supported ℂ _ ?_
    have h : (n : ℝ) ≤ energy m := hf (Finsupp.mem_support_iff.2 h0)
    have := he m'
    change (n : ℝ) ≤ energy (m + m')
    rw [map_add]; linarith

/-- The convolution preserves the energy filtration in the right variable. -/
theorem novikovConvolution_filtration_right (he : ∀ m, 0 ≤ energy m) (op : ι₁ → ι₂ → ι₃)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (n : ℕ) (f : FormalLoop.LoopPolynomials (borelBulkCompletion Y₁ d) M ι₁) (g : FormalLoop.LoopPolynomials (borelBulkCompletion Y₂ d) M ι₂)
    (hg : g ∈ novikovEnergyFiltration Y₂ d energy ι₂ n) :
    novikovConvolution op b f g ∈ novikovEnergyFiltration Y₃ d energy ι₃ n := by
  refine novikovModule_induction ((novikovConvolution op b).flip g) _ f fun m i => ?_
  rw [LinearMap.flip_apply]
  refine novikovModule_induction _ _ g fun m' j => ?_
  rw [novikovConvolution, finsuppConvolution_single, finsuppConvolution_single]
  by_cases h0 : g m' = 0
  · rw [h0]; simp
  · refine Finsupp.single_mem_supported ℂ _ ?_
    have h : (n : ℝ) ≤ energy m' := hg (Finsupp.mem_support_iff.2 h0)
    have := he m
    change (n : ℝ) ≤ energy (m + m')
    rw [map_add]; linarith

/-- The continuous extension of the convolution to the graded Novikov completions. -/
@[blueprint "completed_novikov_convolution"]
def completedNovikovConvolution (he : ∀ m, 0 ≤ energy m) (op : ι₁ → ι₂ → ι₃)
    (hop : ∀ i j, deg₃ (op i j) = deg₁ i + deg₂ j)
    (b : borelBulkCompletion Y₁ d →ₗ[ℂ] borelBulkCompletion Y₂ d →ₗ[ℂ] borelBulkCompletion Y₃ d)
    (c : ℤ) (hb : ∀ u v x y, x ∈ coefficientPiece Y₁ d u → y ∈ coefficientPiece Y₂ d v →
      b x y ∈ coefficientPiece Y₃ d (u + v + c)) :
    gradedNovikovCompletion Y₁ d degM energy deg₁ →ₗ[ℂ]
      gradedNovikovCompletion Y₂ d degM energy deg₂ →ₗ[ℂ]
        gradedNovikovCompletion Y₃ d degM energy deg₃ :=
  bilinearMap
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)) degM deg₁) (novikovEnergyFiltration Y₁ d energy ι₁)
    (novikovEnergyFiltration_antitone Y₁ d energy)
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)) degM deg₂) (novikovEnergyFiltration Y₂ d energy ι₂)
    (novikovEnergyFiltration_antitone Y₂ d energy)
    (FormalLoop.loopDegreePiece (NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)) degM deg₃) (novikovEnergyFiltration Y₃ d energy ι₃)
    (novikovEnergyFiltration_antitone Y₃ d energy)
    (novikovConvolution op b) c
    (novikovConvolution_mem degM deg₁ deg₂ deg₃ op hop b c hb)
    (novikovConvolution_filtration_left energy he op b)
    (novikovConvolution_filtration_right energy he op b)

end HodgeAtoms.EquivariantLoop
