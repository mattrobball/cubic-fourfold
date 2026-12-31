module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.linear
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.sums.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_target
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support

public section

namespace HodgeAtoms

/-- Translated scalars: a family indexed by curve classes has reindexings along the translated
chamber exponents and along the translated substitution exponents, and the latter can be computed
through the exponents of the centres. -/
private theorem frameApprox_translated_scalars {Λ D M : Type} [AddCommGroup Λ]
    (σ₁ : Λ →+ Λ) (σ₂ : Λ →+ ℤ) (hla : Function.Injective fun l : Λ => (σ₁ l, σ₂ l))
    {stride : ℤ} (hstride : stride ≠ 0) (δ : Λ) (coord : D → Λ) (hcoord : Function.Injective coord)
    (h1 : ∀ d, σ₁ (coord d) = coord d) (h2 : ∀ d, σ₂ (coord d) = 0)
    (c : D → M → Polynomial ℂ) (s : Λ → M → Polynomial ℂ) (sz : (Λ × ℤ) → M → Polynomial ℂ)
    (hs : FourierCoefficientReindex coord c s)
    (hsz : FourierCoefficientReindex (fun d => (coord d, (0 : ℤ))) c sz) :
    ∃ cT cLa : (Λ × ℤ) → M → Polynomial ℂ,
      FourierCoefficientReindex (fun d => (coord d + δ, (0 : ℤ))) c cT ∧
      FourierCoefficientReindex (fun d => (σ₁ (coord d + δ), σ₂ (coord d + δ))) c cLa ∧
      FourierCoefficientReindex (fun l : Λ => (l + δ, (0 : ℤ))) s cT ∧
      FourierCoefficientReindex (fun l : Λ => (σ₁ (l + δ), σ₂ (l + δ))) s cLa ∧
      FourierCoefficientReindex (fun l : Λ × ℤ => (l.1 + σ₁ δ, stride * l.2 + σ₂ δ)) sz cLa := by
  have hT : Function.Injective fun l : Λ => (l + δ, (0 : ℤ)) := fun a b hab =>
    add_right_cancel (congrArg Prod.fst hab)
  have hB : Function.Injective fun l : Λ => (σ₁ (l + δ), σ₂ (l + δ)) :=
    hla.comp (add_left_injective δ)
  have hZ : Function.Injective fun l : Λ × ℤ => (l.1 + σ₁ δ, stride * l.2 + σ₂ δ) :=
    frameApprox_injective_prod_add_mul hstride _ _
  obtain ⟨cT, hcT⟩ := fourierCoefficientReindex_exists_of_injective hT s
  obtain ⟨cX, hcX⟩ := fourierCoefficientReindex_exists_of_injective hB s
  obtain ⟨cZ, hcZ⟩ := fourierCoefficientReindex_exists_of_injective hZ sz
  have hX := fourierCoefficientReindex_comp_of_injective _ _ hB _ s cX hs hcX
  have hZ' : FourierCoefficientReindex (fun d => (σ₁ (coord d + δ), σ₂ (coord d + δ))) c cZ :=
    fourierCoefficientReindex_congr_map
      (fun d m _ => Prod.ext (by simp only [Function.comp_apply, map_add, h1])
        (by simp only [Function.comp_apply, map_add, h2, mul_zero]))
      (fourierCoefficientReindex_comp_of_injective _ _ hZ _ sz cZ hsz hcZ)
  have e : cX = cZ := frameApprox_reindex_unique_of_injective (hB.comp hcoord) hX hZ'
  subst e
  exact ⟨cT, cX, fourierCoefficientReindex_comp_of_injective _ _ hT _ s cT hs hcT, hX, hcT, hcX, hcZ⟩

/-- The algebra behind the expansion of a shifted word: from the values of a scalar combination
of frame words and the reindexings of the fixed frame words, the translated word is the sum over
the frame index of the actions of the translated scalars on the three projections. -/
theorem frameApprox_word_algebra {Λ D J HX HT HZ : Type} [AddCommGroup Λ] [LinearOrder J]
    [Ring HX] [Algebra ℂ HX] [Ring HT] [Algebra ℂ HT] [Ring HZ] [Algebra ℂ HZ] (θ : J → ℤ)
    (σ₁ : Λ →+ Λ) (σ₂ : Λ →+ ℤ) (hla : Function.Injective fun l : Λ => (σ₁ l, σ₂ l))
    {stride : ℤ} (hstride : stride ≠ 0) (amp : ℤ) (δ : Λ) (coord : D → Λ)
    (hcoord : Function.Injective coord)
    (h1 : ∀ d, σ₁ (coord d) = coord d) (h2 : ∀ d, σ₂ (coord d) = 0) {K n : ℕ} (phase : Fin n → ℂ)
    (c : Fin K → D → (J →₀ ℕ) → Polynomial ℂ) (s : Fin K → Λ → (J →₀ ℕ) → Polynomial ℂ)
    (sz : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (Fx vx : Fin K → Λ → (J →₀ ℕ) → Polynomial HX) (Ft vt : Fin K → Λ → (J →₀ ℕ) → Polynomial HT)
    (Fz uz : Fin K → Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ)
    (VX : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX)
    (VT : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT)
    (VZ : Fin n → Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ)
    (outX : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX) (outT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT)
    (outZ : Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ)
    (hs : ∀ t, FourierCoefficientReindex coord (c t) (s t) ∧
      FourierChamberScalarAction θ (s t) (Fx t) (vx t) ∧
      FourierChamberScalarAction θ (s t) (Ft t) (vt t))
    (hsz : ∀ t, FourierCoefficientReindex (fun d => (coord d, (0 : ℤ))) (c t) (sz t) ∧
      ∀ j, FourierChamberScalarAction θ (sz t) (Fz t j) (uz t j))
    (hrepT : ∀ t, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (Ft t) (VT t))
    (hrepB : ∀ t, FourierCoefficientReindex (fun l => (σ₁ l, σ₂ l)) (Fx t) (VX t))
    (hrepZ : ∀ t a, FourierCoefficientReindex (fun l : Λ × ℤ => (l.1, stride * l.2 + amp))
      (fun l m => phase a • Fz t a l m) (VZ a t))
    (hT : FourierCoefficientReindex (fun l => (l + δ, (0 : ℤ))) (fun l m => ∑ t, vt t l m) outT)
    (hB : FourierCoefficientReindex (fun l => (σ₁ (l + δ), σ₂ (l + δ)))
      (fun l m => ∑ t, vx t l m) outX)
    (hZ : ∀ a, FourierCoefficientReindex
      (fun l : Λ × ℤ => (l.1 + σ₁ δ, stride * l.2 + amp + σ₂ δ))
      (fun l m => phase a • ∑ t, uz t a l m) (outZ a)) :
    ∃ cT cLa : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      (∀ t, FourierCoefficientReindex (fun d => (coord d + δ, (0 : ℤ))) (c t) (cT t) ∧
        FourierCoefficientReindex (fun d => (σ₁ (coord d + δ), σ₂ (coord d + δ))) (c t) (cLa t)) ∧
      (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT,
        (∀ t, FourierChamberScalarAction θ (cT t) (VT t) (value t)) ∧ outT = ∑ t, value t) ∧
      (∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX,
        (∀ t, FourierChamberScalarAction θ (cLa t) (VX t) (value t)) ∧ outX = ∑ t, value t) ∧
      ∀ a, ∃ value : Fin K → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ,
        (∀ t, FourierChamberScalarAction θ (cLa t) (VZ a t) (value t)) ∧
          outZ a = ∑ t, value t := by
  choose cT cLa hT1 hX1 hT2 hX2 hZ2 using fun t => frameApprox_translated_scalars σ₁ σ₂ hla hstride δ
    coord hcoord h1 h2 (c t) (s t) (sz t) (hs t).1 (hsz t).1
  refine ⟨cT, cLa, fun t => ⟨hT1 t, hX1 t⟩, ?_, ?_, fun a => ?_⟩
  · exact fourierFrameTarget_word θ (fun l => (l, (0 : ℤ))) (fun l => (l + δ, (0 : ℤ))) (δ, 0)
      (fun a b hab => congrArg Prod.fst hab)
      (fun a b hab => add_right_cancel (congrArg Prod.fst hab))
      (fun a b => Prod.ext (add_right_comm a δ b) rfl) s cT Ft vt VT outT (fun t => (hs t).2.2) hT2
      hrepT (fourierCoefficientReindex_congr_map
        (fun l m _ => Prod.ext rfl (add_zero (0 : ℤ)).symm) hT)
  · exact fourierFrameTarget_word θ (fun l => (σ₁ l, σ₂ l)) (fun l => (σ₁ (l + δ), σ₂ (l + δ)))
      (σ₁ δ, σ₂ δ) hla (hla.comp (add_left_injective δ))
      (fun a b => Prod.ext (by simp only [Prod.fst_add, map_add]; exact add_right_comm _ _ _)
        (by simp only [Prod.snd_add, map_add]; exact add_right_comm _ _ _))
      s cLa Fx vx VX outX (fun t => (hs t).2.1) hX2 hrepB
      (fourierCoefficientReindex_congr_map
        (fun l m _ => Prod.ext (map_add σ₁ l δ) (map_add σ₂ l δ)) hB)
  · have hfam : (fun l m => phase a • ∑ t, uz t a l m) =
        fun l m => ∑ t, phase a • uz t a l m := funext₂ fun l m => Finset.smul_sum
    have hZa := hZ a
    rw [hfam] at hZa
    exact fourierFrameTarget_word θ (fun l : Λ × ℤ => (l.1, stride * l.2 + amp))
      (fun l : Λ × ℤ => (l.1 + σ₁ δ, stride * l.2 + σ₂ δ)) (σ₁ δ, σ₂ δ)
      (frameApprox_injective_prod_mul hstride amp)
      (frameApprox_injective_prod_add_mul hstride _ _)
      (fun a b => Prod.ext (add_right_comm _ _ _)
        (by simp only [Prod.snd_add]; ring)) sz cLa (fun t l m => phase a • Fz t a l m)
      (fun t l m => phase a • uz t a l m) (VZ a) (outZ a)
      (fun t => fourierChamberScalarAction_smul_right θ (sz t) (Fz t a) (uz t a) _ ((hsz t).2 a))
      hZ2 (fun t => hrepZ t a) hZa

end HodgeAtoms
