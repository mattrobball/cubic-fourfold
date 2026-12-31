module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.SMul
import Mathlib.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Basic

public noncomputable section

open scoped BigOperators Classical

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The basis coordinates of the generic bulk element: replacing the bulk variables by the
ideal linear generators `gen` puts a single `1` at the matching zero class and singleton
multiplicity, and `0` everywhere else. -/
theorem firstFiber_genericBulk
    {K Λ M : Type} [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    [AddCommMonoid M] [Module ℂ M]
    (b : Module.Basis K ℂ M)
    (D : AddSubmonoid Λ) (e : D →+ ℝ) (p : K → ZMod 2)
    (o : Fin (Fintype.card K) ≃o K) (a : Fin (Fintype.card K))
    (l : Λ × ℤ) (m : K →₀ ℕ) :
    let gen (k : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) k)
    let bulk (l : Λ × ℤ) (n : K →₀ ℕ) : M :=
      if h : l.1 ∈ D then
        ∑ k, ((((gen k).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b k
      else 0
    (b.reindex o.symm.toEquiv).repr (bulk l m) a =
      if l = 0 ∧ m = Finsupp.single (o a) 1 then (1 : ℂ) else 0 := by
  classical
  dsimp only
  rw [Module.Basis.repr_reindex_apply]
  simp only [OrderIso.toEquiv_symm, Equiv.symm_symm, OrderIso.coe_toEquiv]
  have hrepr_sum (f : K → ℂ) :
      b.repr (∑ k, f k • b k) (o a) = f (o a) := by
    rw [map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hD : l.1 ∈ D
  · rw [dite_eq_left hD]
    have hc : ∀ k : K,
        ((((TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) k) :
              𝒮(p,e,LaurentSeries ℂ)).coeff ⟨l.1, hD⟩).coeff m).coeff l.2)
          = if l = 0 ∧ m = Finsupp.single k 1 then (1 : ℂ) else 0 := by
      intro k
      by_cases h0 : l.1 = 0
      · have hsub : (⟨l.1, hD⟩ : D) = 0 := Subtype.ext h0
        rw [hsub, TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X]
        by_cases hm : m = Finsupp.single k 1
        · rw [ite_eq_left hm, HahnSeries.coeff_one]
          by_cases hl2 : l.2 = 0
          · have hl : l = 0 := by
              ext
              · exact h0
              · exact hl2
            rw [ite_eq_left hl2, ite_eq_left ⟨hl, hm⟩]
          · have hl : l ≠ 0 := by
              intro hl
              exact hl2 (congrArg Prod.snd hl)
            rw [ite_eq_right hl2, ite_eq_right (fun hcon => hl hcon.1)]
        · rw [ite_eq_right hm, HahnSeries.coeff_zero,
            ite_eq_right (fun hcon => hm hcon.2)]
      · have hsub : (⟨l.1, hD⟩ : D) ≠ 0 := by
          intro h
          exact h0 (congrArg Subtype.val h)
        rw [TauCeti.NovikovSeries.coeff_single_of_ne hsub,
          TauCeti.SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
          ite_eq_right (fun hcon => h0 (congrArg Prod.fst hcon.1))]
    have hsum_eq :
        (∑ k, ((((TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X p
            (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) k) :
              𝒮(p,e,LaurentSeries ℂ)).coeff ⟨l.1, hD⟩).coeff m).coeff l.2) • b k)
          = ∑ k, (if l = 0 ∧ m = Finsupp.single k 1 then (1 : ℂ) else 0) • b k := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hc k]
    rw [hsum_eq]
    exact hrepr_sum _
  · rw [dite_eq_right hD]
    have hl : l ≠ 0 := by
      intro hl
      apply hD
      rw [hl]
      exact D.zero_mem
    simp [hl]

end HodgeAtoms
