module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme_hom

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a field `k`, a scheme `U` locally of finite type over `k` (locally Noetherian), and an
integer `n`, the canonical additive group homomorphism `CH_n(h_U) →+ Chow.ChowGroup U n` sending the
class of an `n`-cycle `α` on `h_U` to the class of the `n`-cycle `y ↦ α(φ(y))` on `U`. -/
@[blueprint "stack_chow_scheme_hom"]
def chowGroupSchemeStackHom (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) :
    ChowGroup (schemeStack U) n →+ Chow.ChowGroup U n :=
  ChowGroup.lift
    (Chow.cycleClass.comp (cyclesSchemeStackHom U n))
    (by
      intro α hα
      obtain ⟨e, he⟩ := exists_addEquiv_chowGroup_schemeStack k U n
      have h1 : e (ChowGroup.cycleClass α) = Chow.cycleClass (cyclesSchemeStackHom U n α) :=
        he α (cyclesSchemeStackHom U n α) (fun _ => rfl)
      have h0 : ChowGroup.cycleClass α = 0 :=
        ChowGroup.cycleClass_eq_zero_iff.mpr hα
      rw [h0, map_zero] at h1
      exact h1.symm)

end HodgeAtoms.Stack
