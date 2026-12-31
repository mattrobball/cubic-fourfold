module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.ratequiv
import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import TauCeti.AlgebraicGeometry.Chow.Basic

/-! # The Chow group of the stack of a scheme

For a scheme `U` locally of finite type over a field, the Chow group `CH_n(h_U)` of its stack
(`def.chow.stack_chow_group`) is TauCeti's Chow group `Chow.ChowGroup U n`, compatibly with the
identification of cycles of `def.chow.stack_cycles_scheme`; tensoring with `ℚ`, the rational
Chow group `CH_n(h_U) ⊗ ℚ` is `Chow.ChowGroup U n ⊗ ℚ`. Statement now, proof open.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a field `k`, a scheme `U` locally of finite type over `k` and an integer `n`, there is an
isomorphism of groups `e : CH_n(h_U) ≃ Chow.ChowGroup U n` sending the class of an `n`-cycle `α`
on `h_U` to the class of the `n`-cycle `β` on `U` with `β(y) = α(φ(y))` for every point `y`,
where `φ : U → |h_U|` is the map given by the identity of `h_U`. -/
@[blueprint "def.chow.stack_chow_scheme"]
theorem exists_addEquiv_chowGroup_schemeStack (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) :
    ∃ e : ChowGroup (schemeStack U) n ≃+ Chow.ChowGroup U n,
      ∀ (α : cyclesOfDimension (schemeStack U) n) (β : Chow.cyclesOfDimension U n),
        (∀ y : U, (β : AlgebraicCycle U ℤ) y =
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack U))) ℤ)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y)) →
        e (ChowGroup.cycleClass α) = Chow.cycleClass β := by
  obtain ⟨e₀, he₀⟩ := exists_addEquiv_cyclesOfDimension_schemeStack U n
  have hsub : ∀ α : cyclesOfDimension (schemeStack U) n,
      α ∈ RatEquiv (schemeStack U) n ↔ e₀ α ∈ Chow.RatEquiv U n :=
    stack_chow_scheme_ratequiv k U n e₀ he₀
  let φ : cyclesOfDimension (schemeStack U) n →+ Chow.ChowGroup U n :=
    Chow.cycleClass.comp e₀.toAddMonoidHom
  have hker : AddMonoidHom.ker φ = RatEquiv (schemeStack U) n := by
    ext α
    constructor
    · intro hα
      apply (hsub α).mpr
      rw [AddMonoidHom.mem_ker] at hα
      exact Chow.cycleClass_eq_zero_iff.mp hα
    · intro hα
      rw [AddMonoidHom.mem_ker]
      exact Chow.cycleClass_eq_zero_iff.mpr ((hsub α).mp hα)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨x, hx⟩ := Chow.cycleClass_surjective q
    exact ⟨e₀.symm x, by simp [φ, hx]⟩
  let ψ := ChowGroup.lift φ hker.ge
  have hψ (α : cyclesOfDimension (schemeStack U) n) :
      ψ (ChowGroup.cycleClass α) = φ α :=
    ChowGroup.lift_cycleClass φ hker.ge α
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a b
      obtain ⟨α, rfl⟩ := ChowGroup.cycleClass_surjective a
      obtain ⟨β, rfl⟩ := ChowGroup.cycleClass_surjective b
      intro h
      rw [hψ, hψ] at h
      apply ChowGroup.cycleClass_eq_cycleClass_iff.mpr
      rw [← hker, AddMonoidHom.mem_ker, map_sub, h, sub_self]
    · intro z
      obtain ⟨α, rfl⟩ := hsurj z
      exact ⟨ChowGroup.cycleClass α, hψ α⟩
  refine ⟨AddEquiv.ofBijective ψ hbij, ?_⟩
  intro α β h
  have hβ : β = e₀ α := by
    apply Subtype.ext
    exact Function.locallyFinsuppWithin.ext fun y => by rw [h y, he₀ α y]
  change ψ (ChowGroup.cycleClass α) = _
  rw [hψ, hβ]
  rfl

end HodgeAtoms.Stack
