module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import all HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution

public noncomputable section

namespace HodgeAtoms

@[blueprint "novikov_super_substitution_def"]
theorem NovikovSuperSubstitution_def
    {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (f out : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy) :
    NovikovSuperSubstitution parity energy V f out =
    (∀ d n,
    let term (t : D × (K →₀ ℕ)) : L :=
      (f.coeff t.1).coeff t.2 *
        (((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)).coeff d).coeff n
    (Function.support term).Finite ∧ (out.coeff d).coeff n = ∑ᶠ t, term t) := by
  rfl

/-- Substitution into the coordinate generator `X α` (as a Novikov single at
zero) returns exactly `V α`: the only nonzero source term is
`(0, Finsupp.single α 1)`, whose ordered product is `V α`. -/
@[blueprint "novikov_super_substitution_single_X_iff"]
theorem NovikovSuperSubstitution_single_X_iff
    {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (α : K)
    (out : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy) :
    NovikovSuperSubstitution parity energy V
        (TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) α)) out ↔
      out = V α := by
  classical
  have hcoeff_ne : ∀ t : D × (K →₀ ℕ), t ≠ (0, Finsupp.single α 1) →
      ((((TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) α) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff
        t.1).coeff t.2) = 0) := by
    intro t ht
    by_cases hδ : t.1 = 0
    · have hm : t.2 ≠ Finsupp.single α 1 := by
        intro hm
        exact ht (Prod.ext hδ hm)
      rw [hδ, TauCeti.NovikovSeries.coeff_single_same]
      exact TauCeti.SuperMvPowerSeries.coeff_X_ne hm
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hδ,
        TauCeti.SuperMvPowerSeries.coeff_zero]
  have hterm_ne : ∀ (d : D) (n : K →₀ ℕ) (t : D × (K →₀ ℕ)),
      t ≠ (0, Finsupp.single α 1) →
      (((TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) α) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff
        t.1).coeff t.2) *
        (((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)).coeff d).coeff n = 0 := by
    intro d n t ht
    rw [hcoeff_ne t ht, zero_mul]
  have hterm0 : ∀ (d : D) (n : K →₀ ℕ),
      (((TauCeti.NovikovSeries.single (0 : D)
          (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) α) :
        TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff
        0).coeff (Finsupp.single α 1)) *
        (((TauCeti.NovikovSeries.single (0 : D) 1) *
          ((((Finsupp.single α 1).support.sort).map
            fun i => V i ^ (Finsupp.single α 1) i).prod)).coeff d).coeff n =
        ((V α).coeff d).coeff n := by
    intro d n
    have hsupp : (Finsupp.single α 1).support = {α} :=
      Finsupp.support_single α one_ne_zero
    rw [hsupp, Finset.sort_singleton]
    simp
  have hiff : ∀ out : TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy,
      NovikovSuperSubstitution parity energy V
          (TauCeti.NovikovSeries.single (0 : D)
            (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) α)) out ↔
        ∀ d n, (out.coeff d).coeff n = ((V α).coeff d).coeff n := by
    intro out
    rw [NovikovSuperSubstitution_def]
    constructor
    · intro h d n
      obtain ⟨-, heq⟩ := h d n
      rw [heq, finsum_eq_single _ (0, Finsupp.single α 1)
        (fun t ht => hterm_ne d n t ht)]
      exact hterm0 d n
    · intro h d n
      refine ⟨?_, ?_⟩
      · apply Set.Finite.subset (Set.finite_singleton (0, Finsupp.single α 1))
        intro t ht
        by_contra ht0
        exact ht (hterm_ne d n t (by simpa using ht0))
      · rw [h d n, finsum_eq_single _ (0, Finsupp.single α 1)
          (fun t ht => hterm_ne d n t ht)]
        exact (hterm0 d n).symm
  rw [hiff out]
  constructor
  · intro h
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext n
    exact h d n
  · intro h d n
    rw [h]

/-- An admissible substitution has at most one output: both outputs have the
same coefficients, namely the defining finite sum. -/
@[blueprint "novikov_super_substitution_unique_output"]
theorem NovikovSuperSubstitution_unique_output
    {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (f out out' : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (h : NovikovSuperSubstitution parity energy V f out)
    (h' : NovikovSuperSubstitution parity energy V f out') :
    out = out' := by
  rw [NovikovSuperSubstitution_def] at h h'
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext n
  exact ((h d n).2).trans (h' d n).2.symm

end HodgeAtoms
