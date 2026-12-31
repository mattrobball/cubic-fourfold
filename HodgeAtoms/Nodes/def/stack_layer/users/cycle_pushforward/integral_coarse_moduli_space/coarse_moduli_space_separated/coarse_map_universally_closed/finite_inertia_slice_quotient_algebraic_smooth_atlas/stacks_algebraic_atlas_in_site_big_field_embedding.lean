module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_big_field
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.SetTheory.Cardinal.Rat
public import Mathlib.Algebra.Algebra.ZMod

/-!
# Fields of cardinal at most μ embed into the big field of their characteristic

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_centre_index`:
`bigField C q` (algebraic closure of the rational function field in `C`-variables over the prime
field of characteristic `q`) has cardinal at most `μ = #C`, and every field of cardinal at most
`μ` embeds in the big field of its own characteristic: send a transcendence basis into distinct
variables, extend through the fraction field of the polynomial ring to the subfield generated
by the basis, and then to the whole field by algebraicity and algebraic closedness.
-/

public section

open Cardinal

namespace HodgeAtoms.Stack

universe u

/-- Let `C` be a type of cardinal `μ ≥ ℵ₀`. Then `#(bigField C q) ≤ μ` for every characteristic
index `q`, and every field of cardinal at most `μ` admits an injective ring morphism into
`bigField C q` for some `q` (the index of its own characteristic). -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_big_field_embedding"]
theorem bigField_embedding {C : Type u} {μ : Cardinal.{u}} (hC : #C = μ) (hμ : ℵ₀ ≤ μ) :
    (∀ q : Option {p : ℕ // p.Prime}, #(bigField C q) ≤ μ) ∧
      ∀ (K : Type u) [Field K], #K ≤ μ →
        ∃ (q : Option {p : ℕ // p.Prime}) (f : K →+* bigField C q), Function.Injective f := by
  have hcard : ∀ (F : Type) [Field F], #F ≤ ℵ₀ →
      #(AlgebraicClosure (FractionRing (MvPolynomial C F))) ≤ μ := by
    intro F _ hF
    calc #(AlgebraicClosure (FractionRing (MvPolynomial C F)))
        ≤ max #(FractionRing (MvPolynomial C F)) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial C F) ℵ₀ := by rw [FractionRing.cardinalMk]
      _ ≤ μ := by
        have h := MvPolynomial.cardinalMk_le_max_lift (σ := C) (R := F)
        refine max_le (h.trans ?_) hμ
        rw [hC]
        refine sup_le (sup_le ?_ (Cardinal.lift_id' μ).le) hμ
        exact (Cardinal.lift_le.mpr hF).trans (Cardinal.lift_aleph0.le.trans hμ)
  refine ⟨fun q => ?_, fun K _ hKμ => ?_⟩
  · cases q with
    | none => exact hcard ℚ (Cardinal.mkRat).le
    | some p =>
      haveI : Fact p.1.Prime := ⟨p.2⟩
      haveI : NeZero p.1 := ⟨p.2.pos.ne'⟩
      exact hcard (ZMod p.1) (Cardinal.lt_aleph0_of_finite _).le
  · -- Embed `K` into the algebraic closure of a rational function field over its prime field.
    have embed : ∀ (F : Type) [Field F] [Algebra F K],
        ∃ f : K →+* AlgebraicClosure (FractionRing (MvPolynomial C F)), Function.Injective f := by
      intro F _ _
      -- The variables of `C`, as an algebraically independent family in the target.
      set w : C → AlgebraicClosure (FractionRing (MvPolynomial C F)) :=
        fun c => algebraMap (FractionRing (MvPolynomial C F)) _
          (algebraMap (MvPolynomial C F) (FractionRing (MvPolynomial C F)) (MvPolynomial.X c))
        with hwdef
      have hw : AlgebraicIndependent F w := by
        have hcomp : (MvPolynomial.aeval w : MvPolynomial C F →ₐ[F]
              AlgebraicClosure (FractionRing (MvPolynomial C F))) =
            ((Algebra.ofId (FractionRing (MvPolynomial C F))
              (AlgebraicClosure (FractionRing (MvPolynomial C F)))).restrictScalars F).comp
              ((Algebra.ofId (MvPolynomial C F)
                (FractionRing (MvPolynomial C F))).restrictScalars F) := by
          ext c
          simp only [hwdef, MvPolynomial.aeval_X, AlgHom.comp_apply,
            AlgHom.restrictScalars_apply, Algebra.ofId_apply]
        rw [algebraicIndependent_iff_injective_aeval, hcomp]
        exact ((algebraMap (FractionRing (MvPolynomial C F))
          (AlgebraicClosure (FractionRing (MvPolynomial C F)))).injective).comp
            (IsFractionRing.injective (MvPolynomial C F) (FractionRing (MvPolynomial C F)))
      obtain ⟨s, hv⟩ := exists_isTranscendenceBasis F K
      have hsμ : #↥s ≤ μ := (Cardinal.mk_le_of_injective hv.1.injective).trans hKμ
      obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (hsμ.trans_eq hC.symm)
      have hcomp : AlgebraicIndependent F (w ∘ ⇑j) := hw.comp ⇑j j.injective
      let φ0 : MvPolynomial ↥s F →ₐ[F]
          AlgebraicClosure (FractionRing (MvPolynomial C F)) :=
        MvPolynomial.aeval (w ∘ ⇑j)
      have hφ0inj : Function.Injective φ0 :=
        algebraicIndependent_iff_injective_aeval.mp hcomp
      let ψ : FractionRing (MvPolynomial ↥s F) →ₐ[F]
          AlgebraicClosure (FractionRing (MvPolynomial C F)) :=
        IsFractionRing.liftAlgHom hφ0inj
      let K0 := IntermediateField.adjoin F (Set.range ((↑) : ↥s → K))
      let g : ↥K0 →ₐ[F] AlgebraicClosure (FractionRing (MvPolynomial C F)) :=
        ψ.comp hv.1.aevalEquivField.symm.toAlgHom
      have hg : Function.Injective g :=
        ψ.toRingHom.injective.comp hv.1.aevalEquivField.symm.injective
      letI : Algebra ↥K0 (AlgebraicClosure (FractionRing (MvPolynomial C F))) :=
        g.toRingHom.toAlgebra
      haveI : Algebra.IsAlgebraic ↥K0 K := hv.isAlgebraic_field
      let liftK : K →ₐ[↥K0] AlgebraicClosure (FractionRing (MvPolynomial C F)) :=
        IsAlgClosed.lift
      exact ⟨liftK.toRingHom, liftK.toRingHom.injective⟩
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · haveI : Fact (ringChar K).Prime := ⟨hp⟩
      haveI : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
      obtain ⟨f, hf⟩ := embed (ZMod (ringChar K))
      exact ⟨some ⟨ringChar K, hp⟩, f, hf⟩
    · haveI : CharP K 0 := h0 ▸ inferInstanceAs (CharP K (ringChar K))
      haveI : CharZero K := CharP.charP_to_charZero K
      obtain ⟨f, hf⟩ := embed ℚ
      exact ⟨none, f, hf⟩

end HodgeAtoms.Stack
