module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.repr_coeff_homogeneous

public noncomputable section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- The Fourier input of weight `d` attached to a class concentrated in degree `d`:
on the zero curve class and with no Novikov variable it is the lifted basis expansion
of the class; everywhere else it vanishes. A transparent renaming (abbrev) of the inline
input map: the initial-slice-columns iff spells the map inline, and the homogeneous-input
and source-filtration lemmas must see the named and inline forms as the same function. -/
noncomputable abbrev fourierInputOfReprHomogeneous
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    {D J : Type} [Zero D] {N : ℕ}
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ))
    {d : ℕ} (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y d)) :
    D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
  fun δ m => if δ = 0 ∧ m = 0 then
    Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
      (b.repr (DirectSum.of _ d v))
  else 0

/-- The input of weight `d` attached to a class concentrated in degree `d` satisfies the
positive input weight condition: the only nonzero components sit at the zero curve class and
the trivial monomial, and the coefficients of its polynomial coordinates have the expected
total degree. -/
theorem fourierPositiveInputWeight_mapDomain_repr
    {D J : Type} [Zero D] {N : ℕ}
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ)]
    (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing Y ℂ))
    (degree : Fin N → ℕ) (hdeg : ∀ i k, k ≠ degree i → (b i) k = 0)
    (hcompHom : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing Y ℂ),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p * y)
    (curve : D → ℤ) (hcurve0 : curve 0 = 0)
    (bulk : J → ℤ)
    {d : ℕ} (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y d)) :
    FourierPositiveInputWeight curve bulk degree (d : ℤ)
      (fourierInputOfReprHomogeneous (D := D) (J := J) b v) := by
  classical
  let pIn : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
    fourierInputOfReprHomogeneous (D := D) (J := J) b v
  show FourierPositiveInputWeight curve bulk degree (d : ℤ) pIn
  rw [fourierPositiveInputWeight_iff]
  refine ⟨fun δ m hodd => ?_, fun δ m a z k hk => ?_⟩
  · by_cases hdm : δ = 0 ∧ m = 0
    · obtain ⟨-, rfl⟩ := hdm
      obtain ⟨j, -, hj⟩ := hodd
      have h1 : (1 : ℕ) < (0 : (J →₀ ℕ)) j := hj
      rw [Finsupp.zero_apply] at h1
      exact absurd h1 (by omega)
    · rw [show pIn δ m = 0 from ite_eq_right hdm]
  · by_cases hdm : δ = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      have hmap : ∀ (a' : Fin N) (z' : ℕ),
          (Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))) (a', z') =
            if z' = 0 then b.repr (DirectSum.of _ d v) a' else 0 := by
        intro a' z'
        by_cases hz' : z' = 0
        · subst hz'
          rw [ite_eq_left rfl]
          exact Finsupp.mapDomain_apply_of_injective (f := fun i : Fin N => (i, (0 : ℕ)))
            (fun i j hij => congrArg Prod.fst hij) _ a'
        · rw [ite_eq_right hz']
          exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨b', hb'⟩ =>
            hz' (congrArg Prod.snd hb').symm
      rw [show pIn 0 0 = _ from ite_eq_left ⟨rfl, rfl⟩, hmap] at hk
      by_cases hz : z = 0
      · subst hz
        rw [ite_eq_left rfl] at hk
        have h :=
          borelCohomologyRing_repr_coeff_eq_zero_of_homogeneous (Y := Y) b degree hdeg hcompHom
            v a k hk
        have h2 : (degree a : ℤ) + 2 * (k : ℤ) = (d : ℤ) := by exact_mod_cast h
        rw [hcurve0, Finsupp.sum_zero_index]
        push_cast
        omega
      · rw [ite_eq_right hz, Polynomial.coeff_zero] at hk
        exact absurd rfl hk
    · rw [show pIn δ m = 0 from ite_eq_right hdm, Finsupp.zero_apply, Polynomial.coeff_zero] at hk
      exact absurd rfl hk

end HodgeAtoms
