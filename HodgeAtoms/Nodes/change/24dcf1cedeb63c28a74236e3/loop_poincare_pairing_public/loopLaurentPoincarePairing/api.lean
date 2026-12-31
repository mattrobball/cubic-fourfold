module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bilinear_completion_symmetric
import TauCeti.Data.Finset.MulAntidiagonal
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution

public noncomputable section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (he : ∀ a, 0 ≤ energy a)

/-- The loop pairing is the completed convolution of the coefficient pairing. -/
theorem loopLaurentPoincarePairing_eq_convolution :
    loopLaurentPoincarePairing m hY d degM energy he =
      completedLaurentNovikovConvolution degM energy he
        (completedBorelPoincarePairing m hY d) (-(2 * m))
        (completedBorelPoincarePairing_mem m hY d) := by
  rfl

/-- Symmetry of the Laurent-Novikov convolution extends to its energy completion. -/
theorem loopLaurentPoincarePairing_symmetric_of_convolution
    (hs : ∀ u v f g, f ∈ laurentNovikovDegreePiece Y d degM u →
      g ∈ laurentNovikovDegreePiece Y d degM v →
      laurentNovikovConvolution (completedBorelPoincarePairing m hY d) f g =
        (u * v).negOnePow • laurentNovikovConvolution (completedBorelPoincarePairing m hY d) g f)
    (u v : ℤ) (x y : gradedLaurentNovikovCompletion Y d degM energy)
    (hx : x ∈ piece (laurentNovikovDegreePiece Y d degM)
      (laurentNovikovEnergyFiltration Y d energy) (laurentNovikovEnergyFiltration_antitone Y d energy) u)
    (hy : y ∈ piece (laurentNovikovDegreePiece Y d degM)
      (laurentNovikovEnergyFiltration Y d energy) (laurentNovikovEnergyFiltration_antitone Y d energy) v) :
    loopLaurentPoincarePairing m hY d degM energy he x y =
      (u * v).negOnePow • loopLaurentPoincarePairing m hY d degM energy he y x := by
  rw [loopLaurentPoincarePairing, completedLaurentNovikovConvolution]
  exact bilinearMap_symmetric _ _ _ _ _ _ _ _ _ _ _ (fun u v => (u * v).negOnePow) hs u v x y hx hy

/-- Even Novikov degrees and graded coefficient symmetry give graded Laurent convolution symmetry. -/
theorem laurentNovikovConvolution_symmetric
    (hdeg : ∀ a : M, Even (degM a))
    (hs : ∀ u v x y, x ∈ coefficientPiece Y d u → y ∈ coefficientPiece Y d v →
      completedBorelPoincarePairing m hY d x y =
        (u * v).negOnePow • completedBorelPoincarePairing m hY d y x)
    (u v : ℤ) (f g : LaurentNovikovModule M (borelBulkCompletion Y d))
    (hf : f ∈ laurentNovikovDegreePiece Y d degM u)
    (hg : g ∈ laurentNovikovDegreePiece Y d degM v) :
    laurentNovikovConvolution (completedBorelPoincarePairing m hY d) f g =
      (u * v).negOnePow • laurentNovikovConvolution (completedBorelPoincarePairing m hY d) g f := by
  classical
  rw [mem_laurentNovikovDegreePiece_iff] at hf hg
  letI : AddCommGroup (LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d)) := inferInstance
  letI : Module ℂ (LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d)) := inferInstance
  letI : AddCommGroup (LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ]
      LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d)) := inferInstance
  letI : Module ℂ (LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ]
      LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d)) := inferInstance
  let B := laurentNovikovConvolution (M := M) (completedBorelPoincarePairing m hY d)
  let L : LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ]
      LaurentNovikovModule M (borelBulkCompletion Y d) →ₗ[ℂ]
        LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d) :=
    B - ((u * v).negOnePow : ℂ) • B.flip
  have hsingle : ∀ a b, L (Finsupp.single a (f a)) (Finsupp.single b (g b)) = 0 := by
    intro a b
    have hsign (i j : ℤ) :
        ((u - degM a + 2 * i) * (v - degM b + 2 * j)).negOnePow = (u * v).negOnePow := by
      apply (Int.negOnePow_eq_iff _ _).2
      obtain ⟨ka, hka⟩ := hdeg a
      obtain ⟨kb, hkb⟩ := hdeg b
      refine ⟨-ka * v - kb * u + 2 * ka * kb + i * v + j * u -
        2 * i * kb - 2 * j * ka + 2 * i * j, ?_⟩
      rw [hka, hkb]
      ring
    have hHahn :
        HahnModule.convolution ℤ (completedBorelPoincarePairing m hY d)
            (HahnModule.of ℂ (f a)) (HahnModule.of ℂ (g b)) =
          (u * v).negOnePow • HahnModule.convolution ℤ (completedBorelPoincarePairing m hY d)
            (HahnModule.of ℂ (g b)) (HahnModule.of ℂ (f a)) := by
      apply HahnSeries.ext
      funext k
      simp only [HahnSeries.coeff_smul, HahnModule.coeff_convolution, Equiv.symm_apply_apply]
      rw [Finset.sum_antidiagonal_swap (f a).isPWO_support (g b).isPWO_support k
        (fun i j => completedBorelPoincarePairing m hY d ((f a).coeff i) ((g b).coeff j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ij hij
      rw [hs _ _ _ _ (hf a ij.2) (hg b ij.1), hsign]
    simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      Int.cast_smul_eq_zsmul, sub_eq_zero]
    simp only [B, laurentNovikovConvolution, finsuppConvolution_single,
      LinearMap.compl₁₂_apply, HahnModule.ofLinearEquiv_apply, Finsupp.smul_single]
    rw [add_comm b a]
    simpa only [LinearEquiv.coe_toLinearMap, HahnModule.ofLinearEquiv_apply,
      Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ] using congrArg (Finsupp.single (a + b)) hHahn
  have hz : L f g ∈ (⊥ : Submodule ℂ (LaurentNovikovModule M (borelBulkCompletion PUnit.{1} d))) := by
    refine laurentModule_induction (L.flip g) ⊥ f ?_
    intro a
    change L (Finsupp.single a (f a)) g ∈ ⊥
    refine laurentModule_induction (L (Finsupp.single a (f a))) ⊥ g ?_
    intro b
    simpa only [Submodule.mem_bot] using hsingle a b
  have hz' : L f g = 0 := (Submodule.mem_bot ℂ).mp hz
  simpa only [L, B, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, sub_eq_zero] using hz'

end HodgeAtoms.EquivariantLoop
