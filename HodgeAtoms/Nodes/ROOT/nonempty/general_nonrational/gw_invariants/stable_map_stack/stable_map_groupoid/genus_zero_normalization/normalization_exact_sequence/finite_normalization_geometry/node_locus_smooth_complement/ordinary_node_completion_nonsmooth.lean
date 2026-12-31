module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.RegularSmooth.SchemeForms
public import Hironaka.Algebra.RegularSmooth.Regular
public import Hironaka.Algebra.Local.Regular
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.LocalRing

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement

noncomputable section

universe u

/-- A closed point with ordinary-node completed local algebra is outside the smooth locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.ordinary_node_completion_nonsmooth"]
theorem ordinaryNodeCompletionNonsmooth
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    (hρft : LocallyOfFiniteType ρ) (hρqc : QuasiCompact ρ) (hD : IsReduced D)
    (x : D) (hx : IsClosed ({x} : Set D)) :
    letI : IsNoetherianRing (CommRingCat.of k) := by
      rw [isNoetherianRing_iff]
      infer_instance
    letI : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    letI : LocallyOfFinitePresentation ρ :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType).2 hρft
    let R := D.presheaf.stalk x
    letI : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
    letI : Algebra k R :=
      RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
    let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
    Nonempty
      (AlgEquiv k C
        (MvPowerSeries (Fin 2) k ⧸
          Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k)))) →
      x ∉ ρ.smoothLocus := by
  intro R C hnode hsmooth
  have hIsRegularAt : D.IsRegularAt x :=
    @AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus k inferInstance D ρ hρft x hsmooth
  have hRregular : IsRegularLocalRing R :=
    (AlgebraicGeometry.Scheme.isRegularAt_iff).mp hIsRegularAt
  have hCregular : IsRegularLocalRing C := by
    -- The maximal-ideal completion of a Noetherian regular local ring is regular.
    letI : IsRegularLocalRing R := hRregular
    exact (TauCeti.AdicCompletion.isRegularLocalRing_iff
      (R := R) (I := IsLocalRing.maximalIdeal R) le_rfl).2 hRregular
  let Q := MvPowerSeries (Fin 2) k ⧸
    Ideal.span
      ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
        MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
        Set (MvPowerSeries (Fin 2) k))
  have hTransfer : ∀ [Algebra k C],
      Nonempty (AlgEquiv k C Q) → IsRegularLocalRing C → False := by
    intro _ hnode hCregular
    obtain ⟨e⟩ := hnode
    have hQregular : IsRegularLocalRing Q :=
      @IsRegularLocalRing.of_ringEquiv C inferInstance hCregular Q inferInstance e.toRingEquiv
    have hQdomain : IsDomain Q :=
      @IsLocalRing.isDomain_of_isRegularLocalRing Q inferInstance hQregular
    have hQnotDomain : ¬ IsDomain Q := by
      intro hQdomain
      let x₀ : Q := Ideal.Quotient.mk _ (MvPowerSeries.X (σ := Fin 2) (R := k) 0)
      let x₁ : Q := Ideal.Quotient.mk _ (MvPowerSeries.X (σ := Fin 2) (R := k) 1)
      have hx₀ : x₀ ≠ 0 := by
        intro h
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h
        rcases Ideal.mem_span_singleton.mp hmem with ⟨a, ha⟩
        have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) ha
        simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
          MvPowerSeries.coeff_monomial_mul] at hc
      have hx₁ : x₁ ≠ 0 := by
        intro h
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h
        rcases Ideal.mem_span_singleton.mp hmem with ⟨a, ha⟩
        have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) ha
        simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
          MvPowerSeries.coeff_monomial_mul] at hc
      have hmul : x₀ * x₁ = 0 := by
        change Ideal.Quotient.mk _ _ = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      have hzero := eq_zero_or_eq_zero_of_mul_eq_zero hmul
      exact hzero.elim hx₀ hx₁
    exact hQnotDomain hQdomain
  let algebraR : Algebra k R :=
    letI : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
    RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
      ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
        (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
  let algebraC : Algebra k C :=
    @AdicCompletion.instAlgebra R k inferInstance inferInstance
      (IsLocalRing.maximalIdeal R) algebraR
  exact @hTransfer algebraC hnode hCregular

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
