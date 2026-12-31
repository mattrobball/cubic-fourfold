module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_public.laurentNovikovMonomial
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient

import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import Mathlib.LinearAlgebra.Quotient.Defs
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_monomial_api.api

public section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ)
  (he : ∀ a, 0 ≤ energy a)

/-- Pairing with a constant monomial acts on each Laurent-Novikov coefficient by the
completed Borel pairing, in either argument. -/
@[blueprint "loop_pairing_constant_coefficient"]
theorem loopPairing_constant_coefficient
    (x : gradedLaurentNovikovCompletion Y d degM energy) (β : M) (n : ℤ)
    (α : BorelCohomologyRing Y ℂ) :
    (laurentNovikovCoefficient PUnit.{1} d degM energy β
      (loopLaurentPoincarePairing m hY d degM energy he x
        (laurentNovikovMonomial Y d degM energy 0 0 (borelBulkConstant Y d α)))).coeff n =
      completedBorelPoincarePairing m hY d
        ((laurentNovikovCoefficient Y d degM energy β x).coeff n) (borelBulkConstant Y d α) ∧
    (laurentNovikovCoefficient PUnit.{1} d degM energy β
      (loopLaurentPoincarePairing m hY d degM energy he
        (laurentNovikovMonomial Y d degM energy 0 0 (borelBulkConstant Y d α)) x)).coeff n =
      completedBorelPoincarePairing m hY d (borelBulkConstant Y d α)
        ((laurentNovikovCoefficient Y d degM energy β x).coeff n) := by
  classical
  let G := laurentNovikovDegreePiece Y d degM
  let F := laurentNovikovEnergyFiltration Y d energy
  let a := laurentNovikovEnergyFiltration_antitone Y d energy
  have hpiece : ∀ (w : ℤ) (z : piece G F a w),
      (laurentNovikovCoefficient PUnit.{1} d degM energy β
        (loopLaurentPoincarePairing m hY d degM energy he z
          (laurentNovikovMonomial Y d degM energy 0 0 (borelBulkConstant Y d α)))).coeff n =
        completedBorelPoincarePairing m hY d
          ((laurentNovikovCoefficient Y d degM energy β z).coeff n) (borelBulkConstant Y d α) ∧
      (laurentNovikovCoefficient PUnit.{1} d degM energy β
        (loopLaurentPoincarePairing m hY d degM energy he
          (laurentNovikovMonomial Y d degM energy 0 0 (borelBulkConstant Y d α)) z)).coeff n =
        completedBorelPoincarePairing m hY d (borelBulkConstant Y d α)
          ((laurentNovikovCoefficient Y d degM energy β z).coeff n) := by
    intro w z
    have hhom : ∀ (v : ℤ) (b : coefficientPiece Y d v),
        (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he z
            (laurentNovikovMonomial Y d degM energy 0 0 b))).coeff n =
          completedBorelPoincarePairing m hY d
            ((laurentNovikovCoefficient Y d degM energy β z).coeff n) b ∧
        (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he
            (laurentNovikovMonomial Y d degM energy 0 0 b) z)).coeff n =
          completedBorelPoincarePairing m hY d b
            ((laurentNovikovCoefficient Y d degM energy β z).coeff n) := by
      intro v b
      let t : ℕ := ⌊energy β⌋₊ + 1
      let S : Submodule ℂ (G w) := (F t).comap (G w).subtype
      let q := proj G F a w t (z : completion G F a)
      let u : G w := Quotient.out q
      have hu : S.mkQ u = q := Quotient.out_eq q
      have hu' : ((F t).comap (G w).subtype).mkQ u = proj G F a w t z := hu
      have hz : laurentNovikovCoefficient Y d degM energy β z = u.val β := by
        apply laurentNovikovCoefficient_of_mem_piece Y d degM energy β w z z.property u
        exact hu
      let B := completedBorelPoincarePairing m hY d
      let b₀ : G v := ⟨Finsupp.single 0 (HahnSeries.single 0 b), by
        simpa using single_mem_laurentNovikovDegreePiece Y d degM v 0 0 b b.property⟩
      have hmon : laurentNovikovMonomial Y d degM energy 0 0 b = of G F a v b₀ := by
        have hcongr : ∀ (p q : ℤ) (e : p = q) (A : G p) (D : G q),
            (A : LaurentNovikovModule M (borelBulkCompletion Y d)) = D →
            of G F a p A = of G F a q D := by
          intro p q e A D h
          subst q
          congr 1
          exact Subtype.ext h
        rw [laurentNovikovMonomial_piece]
        apply hcongr _ _ (by simp) _ _
        simp [b₀]
      have hpairR : (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he z
            (laurentNovikovMonomial Y d degM energy 0 0 b))).coeff n =
          (laurentNovikovConvolution B u.val b₀.val β).coeff n := by
        let G₃ := laurentNovikovDegreePiece PUnit.{1} d degM
        let F₃ := laurentNovikovEnergyFiltration PUnit.{1} d energy
        let a₃ := laurentNovikovEnergyFiltration_antitone PUnit.{1} d energy
        let C := laurentNovikovConvolution (M := M) B
        let c : ℤ := -(2 * (m : ℤ))
        let hG := laurentNovikovConvolution_mem degM B c (completedBorelPoincarePairing_mem m hY d)
        let h₁ := laurentNovikovConvolution_filtration_left energy he B
        let h₂ := laurentNovikovConvolution_filtration_right energy he B
        let out : G₃ (w + v + c) := ⟨C u.val b₀.val, hG w v u.val b₀.val u.property b₀.property⟩
        have hbmem : (of G F a v b₀) ∈ piece G F a v := of_mem_piece G F a v b₀
        have hm : loopLaurentPoincarePairing m hY d degM energy he z
            (laurentNovikovMonomial Y d degM energy 0 0 b) ∈ piece G₃ F₃ a₃ (w + v + c) := by
          rw [hmon, loopLaurentPoincarePairing_eq_convolution, completedLaurentNovikovConvolution_eq_map]
          exact bilinearMap_mem_piece G F a G F a G₃ F₃ a₃ C c hG h₁ h₂ w v z _ z.property hbmem
        have hp : ((F₃ t).comap (G₃ (w + v + c)).subtype).mkQ out =
            proj G₃ F₃ a₃ (w + v + c) t
              (loopLaurentPoincarePairing m hY d degM energy he z
                (laurentNovikovMonomial Y d degM energy 0 0 b)) := by
          rw [hmon, loopLaurentPoincarePairing_eq_convolution, completedLaurentNovikovConvolution_eq_map]
          rw [proj_bilinearMap G F a G F a G₃ F₃ a₃ C c hG h₁ h₂ w v z _ z.property hbmem t]
          rw [proj_of, ← hu', ← Submodule.mkQ_apply ((F t).comap (G v).subtype) b₀,
            quotientBilinear_mk]
        have hc := laurentNovikovCoefficient_of_mem_piece PUnit.{1} d degM energy β
          (w + v + c) _ hm out hp
        exact congrArg (fun s => s.coeff n) hc
      have hpairL : (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he
            (laurentNovikovMonomial Y d degM energy 0 0 b) z)).coeff n =
          (laurentNovikovConvolution B b₀.val u.val β).coeff n := by
        let G₃ := laurentNovikovDegreePiece PUnit.{1} d degM
        let F₃ := laurentNovikovEnergyFiltration PUnit.{1} d energy
        let a₃ := laurentNovikovEnergyFiltration_antitone PUnit.{1} d energy
        let C := laurentNovikovConvolution (M := M) B
        let c : ℤ := -(2 * (m : ℤ))
        let hG := laurentNovikovConvolution_mem degM B c (completedBorelPoincarePairing_mem m hY d)
        let h₁ := laurentNovikovConvolution_filtration_left energy he B
        let h₂ := laurentNovikovConvolution_filtration_right energy he B
        let out : G₃ (v + w + c) := ⟨C b₀.val u.val, hG v w b₀.val u.val b₀.property u.property⟩
        have hbmem : (of G F a v b₀) ∈ piece G F a v := of_mem_piece G F a v b₀
        have hm : loopLaurentPoincarePairing m hY d degM energy he
            (laurentNovikovMonomial Y d degM energy 0 0 b) z ∈ piece G₃ F₃ a₃ (v + w + c) := by
          rw [hmon, loopLaurentPoincarePairing_eq_convolution, completedLaurentNovikovConvolution_eq_map]
          exact bilinearMap_mem_piece G F a G F a G₃ F₃ a₃ C c hG h₁ h₂ v w _ z hbmem z.property
        have hp : ((F₃ t).comap (G₃ (v + w + c)).subtype).mkQ out =
            proj G₃ F₃ a₃ (v + w + c) t
              (loopLaurentPoincarePairing m hY d degM energy he
                (laurentNovikovMonomial Y d degM energy 0 0 b) z) := by
          rw [hmon, loopLaurentPoincarePairing_eq_convolution, completedLaurentNovikovConvolution_eq_map]
          rw [proj_bilinearMap G F a G F a G₃ F₃ a₃ C c hG h₁ h₂ v w _ z hbmem z.property t]
          rw [proj_of, ← hu', ← Submodule.mkQ_apply ((F t).comap (G v).subtype) b₀,
            quotientBilinear_mk]
        have hc := laurentNovikovCoefficient_of_mem_piece PUnit.{1} d degM energy β
          (v + w + c) _ hm out hp
        exact congrArg (fun s => s.coeff n) hc
      have hseriesR (f : LaurentSeries (borelBulkCompletion Y d)) :
          (HahnModule.convolution ℤ B (HahnModule.of ℂ f)
            (HahnModule.of ℂ (HahnSeries.single 0 (b : borelBulkCompletion Y d)))).coeff n =
              B (f.coeff n) b := by
        rw [HahnModule.coeff_convolution]
        simp only [Equiv.symm_apply_apply]
        conv_rhs => rw [← HahnSeries.coeff_single_same (0 : ℤ) (b : borelBulkCompletion Y d)]
        refine Finset.sum_eq_single (n, 0) ?_ ?_
        · intro p hp hn
          have hh := Finset.mem_antidiagonal.mp hp
          have hs : p.2 = 0 := HahnSeries.eq_of_mem_support_single hh.2.1
          have ht : p.1 = n := by simpa [hs] using hh.2.2
          exact (hn (Prod.ext ht hs)).elim
        · intro hn
          by_cases hf : f.coeff n = 0
          · simp [hf]
          by_cases hb : (b : borelBulkCompletion Y d) = 0
          · simp [hb]
          have hp : (n, 0) ∈ Finset.antidiagonal f.isPWO_support
              (HahnSeries.single 0 (b : borelBulkCompletion Y d)).isPWO_support n := by
            simp [Finset.mem_antidiagonal, HahnSeries.mem_support, hf, hb]
          exact (hn hp).elim
      have hseriesL (f : LaurentSeries (borelBulkCompletion Y d)) :
          (HahnModule.convolution ℤ B
            (HahnModule.of ℂ (HahnSeries.single 0 (b : borelBulkCompletion Y d)))
            (HahnModule.of ℂ f)).coeff n = B b (f.coeff n) := by
        rw [HahnModule.coeff_convolution]
        simp only [Equiv.symm_apply_apply]
        conv_rhs => rw [← HahnSeries.coeff_single_same (0 : ℤ) (b : borelBulkCompletion Y d)]
        refine Finset.sum_eq_single (0, n) ?_ ?_
        · intro p hp hn
          have hh := Finset.mem_antidiagonal.mp hp
          have hs : p.1 = 0 := HahnSeries.eq_of_mem_support_single hh.1
          have ht : p.2 = n := by simpa [hs] using hh.2.2
          exact (hn (Prod.ext hs ht)).elim
        · intro hn
          by_cases hf : f.coeff n = 0
          · simp [hf]
          by_cases hb : (b : borelBulkCompletion Y d) = 0
          · simp [hb]
          have hp : (0, n) ∈ Finset.antidiagonal (HahnSeries.single 0 (b : borelBulkCompletion Y d)).isPWO_support
              f.isPWO_support n := by
            simp [Finset.mem_antidiagonal, HahnSeries.mem_support, hf, hb]
          exact (hn hp).elim
      have hconvR : (laurentNovikovConvolution B u.val b₀.val β).coeff n =
          B ((u.val β).coeff n) b := by
        have hc : ∀ f : LaurentNovikovModule M (borelBulkCompletion Y d),
            (laurentNovikovConvolution B f b₀.val β).coeff n = B ((f β).coeff n) b := by
          intro f
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f g hf hg => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply,
              HahnSeries.coeff_add, hf, hg]
          | single i f =>
            change (laurentNovikovConvolution B (Finsupp.single i f)
              (Finsupp.single 0 (HahnSeries.single 0 b)) β).coeff n = _
            rw [laurentNovikovConvolution_single_series]
            by_cases h : i = β
            · subst i
              simp [hseriesR]
            · simp [h]
        exact hc u.val
      have hconvL : (laurentNovikovConvolution B b₀.val u.val β).coeff n =
          B b ((u.val β).coeff n) := by
        have hc : ∀ f : LaurentNovikovModule M (borelBulkCompletion Y d),
            (laurentNovikovConvolution B b₀.val f β).coeff n = B b ((f β).coeff n) := by
          intro f
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f g hf hg => simp only [map_add, Finsupp.add_apply,
              HahnSeries.coeff_add, hf, hg]
          | single i f =>
            change (laurentNovikovConvolution B
              (Finsupp.single 0 (HahnSeries.single 0 b)) (Finsupp.single i f) β).coeff n = _
            rw [laurentNovikovConvolution_single_series]
            by_cases h : i = β
            · subst i
              simp [hseriesL]
            · simp [h]
        exact hc u.val
      rw [hpairR, hpairL, hconvR, hconvL, ← hz]
      exact ⟨rfl, rfl⟩
    have hbulk : ∀ b : borelBulkCompletion Y d,
        (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he z
            (laurentNovikovMonomial Y d degM energy 0 0 b))).coeff n =
          completedBorelPoincarePairing m hY d
            ((laurentNovikovCoefficient Y d degM energy β z).coeff n) b ∧
        (laurentNovikovCoefficient PUnit.{1} d degM energy β
          (loopLaurentPoincarePairing m hY d degM energy he
            (laurentNovikovMonomial Y d degM energy 0 0 b) z)).coeff n =
          completedBorelPoincarePairing m hY d b
            ((laurentNovikovCoefficient Y d degM energy β z).coeff n) := by
      intro b
      obtain ⟨bs, rfl⟩ := (piece_isInternal (borelBulkDegreePiece Y d)
        (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)).surjective b
      induction bs using DirectSum.induction_on with
      | zero => simp
      | of v b => simpa only [DirectSum.coeAddMonoidHom_of] using hhom v b
      | add b c hb hc =>
        simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, hb.1, hb.2, hc.1, hc.2, and_self]
    exact hbulk (borelBulkConstant Y d α)
  obtain ⟨xs, rfl⟩ := (piece_isInternal G F a).surjective x
  induction xs using DirectSum.induction_on with
  | zero => simp
  | of w z => simpa only [DirectSum.coeAddMonoidHom_of] using hpiece w z
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, hx.1, hx.2, hy.1, hy.2, and_self]

end HodgeAtoms.EquivariantLoop
