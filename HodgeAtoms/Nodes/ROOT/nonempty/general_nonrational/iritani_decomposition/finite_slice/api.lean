module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.mirror_conclusion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.mirror_conclusion

public noncomputable section

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Projection of the proof-relevant clauses out of `iritaniFiniteSliceConclusion`. The
bounded body of the conclusion is sealed outside its own module; this is the one place that
opens it, returning the formal-inverse properties of the witness `V`, the substitution
formulas for `τ` and `ς`, homogeneity, the `s`-origin and unit-phase values, the column
vanishing bounds and the unit leading matrix. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.api.iritaniFiniteSliceConclusion_project"]
theorem iritaniFiniteSliceConclusion_project
    {IH E IZ D : Type} [instF : Fintype IH] [instFE : Fintype (IH ⊕ E)] [LinearOrder (IH ⊕ E)]
    [AddCommMonoid D]
    {r : ℕ} {parity : IH ⊕ E → ZMod 2} {energy : D →+ ℝ}
    {degK : IH ⊕ E → ℤ} {degZ : IZ → ℤ} {latdeg : D → ℤ} {du stride s : ℤ}
    {branchOf : E → Fin (r - 1)} {centerOf : E → IZ} {kcolE : E → ℤ}
    {κrepr : (IH ⊕ E) → (IH ⊕ E) → ℂ} {resCoeff : IZ → IH → ℂ}
    {tauOriginCoeff : IH → ℂ} {zetaOriginCoeff : Fin (r - 1) → IZ → ℂ}
    {lambdaPhaseVal : Fin (r - 1) → ℂ} {unitZ : IZ → Prop}
    {Fmat : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ}
    {maps : ((IH ⊕ E) → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (IH → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy) ×
      (Fin (r - 1) → IZ → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)}
    (h : iritaniFiniteSliceConclusion r parity energy degK degZ latdeg du stride s branchOf centerOf
      kcolE κrepr resCoeff tauOriginCoeff zetaOriginCoeff lambdaPhaseVal unitZ Fmat maps) :
    ∃ (V : (IH ⊕ E) → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
      (τmap : IH → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy)
      (ςmap : Fin (r - 1) → IZ → TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy),
      IsAdmissibleCoordinateInverse parity energy maps.1 V ∧
      (∀ i, NovikovSuperSubstitution parity energy V (maps.2.1 i) (τmap i)) ∧
      (∀ j i, NovikovSuperSubstitution parity energy V (maps.2.2 j i) (ςmap j i)) ∧
      (∀ i d n k, (((τmap i).coeff d).coeff n).coeff k ≠ 0 →
        latdeg d + du * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) = 2 - degK (Sum.inl i)) ∧
      (∀ j i d n k, (((ςmap j i).coeff d).coeff n).coeff k ≠ 0 →
        latdeg d + du * k + n.sum (fun α m => (m : ℤ) * (2 - degK α)) = 2 - degZ i) ∧
      (∀ i k, k < s → (((τmap i).coeff 0).coeff 0).coeff k = 0) ∧
      (∀ j i, unitZ i → (((ςmap j i).coeff 0).coeff 0).coeff (-stride) =
        -(((r - 1 : ℕ) : ℂ)) * lambdaPhaseVal j) ∧
      (∀ i j k, (k < 0 ∨ (0 < k ∧ k < s)) →
        (((τmap i).coeff 0).coeff (Finsupp.single (Sum.inl j) 1)).coeff k = 0) ∧
      (∀ i e k, k < s →
        (((τmap i).coeff 0).coeff (Finsupp.single (Sum.inr e) 1)).coeff k = 0) ∧
      (∀ e i k, (k < 0 ∨ (0 < k ∧ k < stride)) →
        (((ςmap (branchOf e) (centerOf e)).coeff 0).coeff
          (Finsupp.single (Sum.inl i) 1)).coeff k = 0) ∧
      (∀ e e' k, k < kcolE e' →
        (((ςmap (branchOf e) (centerOf e)).coeff 0).coeff
          (Finsupp.single (Sum.inr e') 1)).coeff k = 0) ∧
      IsUnit (Matrix.of fun a β =>
        ((((Sum.elim τmap (fun e => ςmap (branchOf e) (centerOf e))) a).coeff 0).coeff
          (Finsupp.single β 1)).coeff (Sum.elim (fun _ => 0) kcolE β)) := by
  obtain ⟨V, τmap, ςmap, -, hAdm, -, -, -, hτsub, hςsub, hτhom, hςhom, hτs, -, -, -, hunitv,
    -, -, -, -, hτcol1, hτcol2, hςcol1, hςcol2, hJunit, -, -⟩ := h
  refine ⟨V, τmap, ςmap, hAdm, hτsub, hςsub,
    fun i d n k h0 => hτhom i d n k h0,
    fun j i d n k h0 => hςhom j i d n k h0,
    hτs, hunitv, hτcol1, hτcol2, hςcol1, hςcol2, ?_⟩
  have hd : ∀ (d₁ d₂ : DecidableEq (IH ⊕ E)), d₁ = d₂ :=
    fun d₁ d₂ => funext fun a => funext fun b => Subsingleton.elim _ _
  have hsem : ∀ (d₁ d₂ : DecidableEq (IH ⊕ E)),
      @Semiring.toMonoid _ (@Matrix.semiring (IH ⊕ E) ℂ Complex.instSemiring instFE d₁) =
      @Semiring.toMonoid _ (@Matrix.semiring (IH ⊕ E) ℂ Complex.instSemiring instFE d₂) := by
    intro d₁ d₂
    rw [hd d₁ d₂]
  let Mlit := Matrix.of fun a β =>
    ((((Sum.elim τmap (fun e => ςmap (branchOf e) (centerOf e))) a).coeff 0).coeff
      (Finsupp.single β 1)).coeff (Sum.elim (fun _ => 0) kcolE β)
  exact Eq.mpr (congrArg (fun s => @IsUnit (Matrix (IH ⊕ E) (IH ⊕ E) ℂ) s Mlit) (hsem _ _)) hJunit

end HodgeAtoms

