module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import TauCeti.Algebra.BigOperators.Finprod

public section
namespace HodgeAtoms

/-- Restrict an intertwining identity to an embedded exponent group. The columns
alone force all terms outside the image to vanish in the restricted sum. -/
theorem slice_connection_reindex
    {L E K M A V : Type} [AddCommGroup L] [AddCommGroup E] [Fintype K]
    [Sub M] [AddCommGroup V] [Module ℂ V]
    (φ : L →+ E) (hinj : Function.Injective φ)
    (v : K → L → M → V) (W : K → E → M → V)
    (hv : ∀ i, FourierCoefficientReindex φ (v i) (W i))
    (f : A → K → ℂ) (sign : M → M → ℤ)
    (src : L → M → A) (srcW : E → M → A)
    (hsrc : ∀ l m, srcW (φ l) m = src l m)
    (out : L → M → V) (outW : E → M → V)
    (hout : ∀ l m, outW (φ l) m = out l m)
    (h : ∀ l m, outW l m = ∑ᶠ s : E × M, sign s.2 m •
      ∑ i, f (srcW s.1 s.2) i • W i (l - s.1) (m - s.2)) :
    ∀ l m, out l m = ∑ᶠ s : L × M, sign s.2 m •
      ∑ i, f (src s.1 s.2) i • v i (l - s.1) (m - s.2) := by
  intro l m
  let g : L × M → E × M := fun x => (φ x.1, x.2)
  have hg : Function.Injective g := by
    intro x y he
    exact Prod.ext (hinj (congrArg Prod.fst he)) (congrArg (@Prod.snd E M) he)
  rw [← hout, h, ← TauCeti.finsum_comp_eq_of_injective hg]
  · refine finsum_congr fun s => ?_
    simp only [g, hsrc, ← map_sub, fourierCoefficientReindex_apply_of_injective (hv _) hinj]
  · intro s hs
    have hz (i : K) : W i (φ l - s.1) (m - s.2) = 0 := by
      refine fourierCoefficientReindex_eq_zero (hv i) _ _ fun d hd => ?_
      exact (hs ⟨(l - d, s.2), Prod.ext (by
        change φ (l - d) = s.1
        rw [map_sub, hd, sub_sub_cancel]) rfl⟩).elim
    simp only [hz, smul_zero, Finset.sum_const_zero]
end HodgeAtoms
